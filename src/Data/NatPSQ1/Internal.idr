||| Atomic store and opaque handles for linear NatPSQ queues.
module Data.NatPSQ1.Internal

import Data.NatPSQ
import Data.SortedMap
import Data.Linear.Ref1

%default total

private
record NatPSQStoreState p v where
  constructor MkNatPSQStoreState
  nextid : Nat
  queues : SortedMap Nat (NatPSQ p v)

||| One atomic store; its allocation counter never reuses identifiers.
export
data NatPSQStore1 : (s : Type) -> (region : Type) ->
                 (p : Type) -> (v : Type) -> Type where
  MkNatPSQStore1 : Ref s (NatPSQStoreState p v)
              -> NatPSQStore1 s region p v

||| Opaque store-local handle. The state token, not the handle, is linear.
export
data NatPSQ1 : (s : Type) -> (region : Type) ->
             (p : Type) -> (v : Type) -> Type where
  MkNatPSQ1 : NatPSQStore1 s region p v -> Nat -> NatPSQ1 s region p v

private
newStore : F1 s (NatPSQStore1 s region p v)
newStore t =
  let ref # t := ref1 (MkNatPSQStoreState 0 Data.SortedMap.empty) t
   in MkNatPSQStore1 ref # t

||| Introduce a fresh abstract store region.
export
withStore : (forall region . NatPSQStore1 s region p v -> F1 s b)
         -> F1 s b
withStore f t =
  let store # t := newStore {region = ()} t
   in f store t

||| Introduce a store for concurrent IO computations.
export
withStoreIO : (forall region . NatPSQStore1 World region p v -> IO b)
           -> IO b
withStoreIO f = do
  store <- runIO (newStore {region = ()})
  f store

||| Allocate an identifier and its queue in one CAS operation.
export
allocateQueue : NatPSQStore1 s region p v -> NatPSQ p v
             -> F1 s (NatPSQ1 s region p v)
allocateQueue store@(MkNatPSQStore1 ref) value t =
  casupdate1 ref
    (\(MkNatPSQStoreState i queues) =>
      ( MkNatPSQStoreState (S i) (Data.SortedMap.insert i value queues)
      , MkNatPSQ1 store i
      )) t

||| Read one immutable snapshot. Nothing means an invalid handle.
export
queryQueue : (NatPSQ p v -> b) -> NatPSQ1 s region p v -> F1 s (Maybe b)
queryQueue f (MkNatPSQ1 (MkNatPSQStore1 ref) i) t =
  let snapshot # t := read1 ref t
      MkNatPSQStoreState _ queues = snapshot
   in (f <$> Data.SortedMap.lookup i queues) # t

||| Commit a new queue and return its associated result atomically.
||| A failed callback leaves the entire store unchanged.
||| Callbacks must be pure: CAS contention may cause reevaluation.
export
updateQueue : (NatPSQ p v -> Maybe (NatPSQ p v, b))
           -> NatPSQ1 s region p v -> F1 s (Maybe b)
updateQueue f (MkNatPSQ1 (MkNatPSQStore1 ref) i) t =
  casupdate1 ref
    (\snapshot@(MkNatPSQStoreState next queues) =>
      case Data.SortedMap.lookup i queues of
        Nothing => (snapshot, Nothing)
        Just old =>
          case f old of
            Nothing => (snapshot, Nothing)
            Just (new, result) =>
              ( MkNatPSQStoreState next (Data.SortedMap.insert i new queues)
              , Just result
              )) t

||| Atomically modify a queue; False means failure, not a missing key.
export
modifyQueue : (NatPSQ p v -> Maybe (NatPSQ p v))
           -> NatPSQ1 s region p v -> F1 s Bool
modifyQueue f queue t =
  let result # t := updateQueue (\old => do
        new <- f old
        Just (new, ())) queue t
   in case result of
        Nothing => False # t
        Just () => True # t

||| Query two queues in one store snapshot.
export
queryQueues : (NatPSQ p v -> NatPSQ p v -> b)
           -> NatPSQ1 s region p v
            -> NatPSQ1 s region p v
            -> F1 s (Maybe b)
queryQueues f (MkNatPSQ1 (MkNatPSQStore1 ref) i) (MkNatPSQ1 _ j) t =
  let snapshot # t := read1 ref t
      MkNatPSQStoreState _ queues = snapshot
   in case (Data.SortedMap.lookup i queues, Data.SortedMap.lookup j queues) of
        (Just x, Just y) => Just (f x y) # t
        _ => Nothing # t

||| Atomically update two distinct queues in one shared store.
||| Failure (including aliased handles) leaves both queues unchanged.
export
updateQueues : (NatPSQ p v -> NatPSQ p v
              -> Maybe (NatPSQ p v, NatPSQ p v, b))
            -> NatPSQ1 s region p v
            -> NatPSQ1 s region p v
            -> F1 s (Maybe b)
updateQueues f (MkNatPSQ1 (MkNatPSQStore1 ref) i) (MkNatPSQ1 _ j) t =
  casupdate1 ref
    (\snapshot@(MkNatPSQStoreState next queues) =>
      if i == j then (snapshot, Nothing)
      else case (Data.SortedMap.lookup i queues,
                 Data.SortedMap.lookup j queues) of
        (Just x, Just y) =>
          case f x y of
            Nothing => (snapshot, Nothing)
            Just (x', y', result) =>
              let updated = Data.SortedMap.insert j y'
                              (Data.SortedMap.insert i x' queues)
               in (MkNatPSQStoreState next updated, Just result)
        _ => (snapshot, Nothing)) t
