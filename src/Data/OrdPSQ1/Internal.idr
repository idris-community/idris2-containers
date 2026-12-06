||| Atomic store and opaque handles for linear OrdPSQ queues.
module Data.OrdPSQ1.Internal

import Data.OrdPSQ
import Data.SortedMap
import Data.Linear.Ref1

%default total

private
record OrdPSQStoreState k p v where
  constructor MkOrdPSQStoreState
  nextid : Nat
  queues : SortedMap Nat (OrdPSQ k p v)

||| One atomic store; its allocation counter never reuses identifiers.
export
data OrdPSQStore1 : (s : Type) -> (region : Type) ->
                 (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkOrdPSQStore1 : Ref s (OrdPSQStoreState k p v)
              -> OrdPSQStore1 s region k p v

||| Opaque store-local handle. The state token, not the handle, is linear.
export
data OrdPSQ1 : (s : Type) -> (region : Type) ->
             (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkOrdPSQ1 : OrdPSQStore1 s region k p v -> Nat -> OrdPSQ1 s region k p v

private
newStore : F1 s (OrdPSQStore1 s region k p v)
newStore t =
  let ref # t := ref1 (MkOrdPSQStoreState 0 Data.SortedMap.empty) t
   in MkOrdPSQStore1 ref # t

||| Introduce a fresh abstract store region.
export
withStore : (forall region . OrdPSQStore1 s region k p v -> F1 s b)
         -> F1 s b
withStore f t =
  let store # t := newStore {region = ()} t
   in f store t

||| Introduce a store for concurrent IO computations.
export
withStoreIO : (forall region . OrdPSQStore1 World region k p v -> IO b)
           -> IO b
withStoreIO f = do
  store <- runIO (newStore {region = ()})
  f store

||| Allocate an identifier and its queue in one CAS operation.
export
allocateQueue : OrdPSQStore1 s region k p v -> OrdPSQ k p v
             -> F1 s (OrdPSQ1 s region k p v)
allocateQueue store@(MkOrdPSQStore1 ref) value t =
  casupdate1 ref
    (\(MkOrdPSQStoreState i queues) =>
      ( MkOrdPSQStoreState (S i) (Data.SortedMap.insert i value queues)
      , MkOrdPSQ1 store i
      )) t

||| Read one immutable snapshot. Nothing means an invalid handle.
export
queryQueue : (OrdPSQ k p v -> b) -> OrdPSQ1 s region k p v -> F1 s (Maybe b)
queryQueue f (MkOrdPSQ1 (MkOrdPSQStore1 ref) i) t =
  let snapshot # t := read1 ref t
      MkOrdPSQStoreState _ queues = snapshot
   in (f <$> Data.SortedMap.lookup i queues) # t

||| Commit a new queue and return its associated result atomically.
||| A failed callback leaves the entire store unchanged.
||| Callbacks must be pure: CAS contention may cause reevaluation.
export
updateQueue : (OrdPSQ k p v -> Maybe (OrdPSQ k p v, b))
           -> OrdPSQ1 s region k p v -> F1 s (Maybe b)
updateQueue f (MkOrdPSQ1 (MkOrdPSQStore1 ref) i) t =
  casupdate1 ref
    (\snapshot@(MkOrdPSQStoreState next queues) =>
      case Data.SortedMap.lookup i queues of
        Nothing => (snapshot, Nothing)
        Just old =>
          case f old of
            Nothing => (snapshot, Nothing)
            Just (new, result) =>
              ( MkOrdPSQStoreState next (Data.SortedMap.insert i new queues)
              , Just result
              )) t

||| Atomically modify a queue; False means failure, not a missing key.
export
modifyQueue : (OrdPSQ k p v -> Maybe (OrdPSQ k p v))
           -> OrdPSQ1 s region k p v -> F1 s Bool
modifyQueue f queue t =
  let result # t := updateQueue (\old => do
        new <- f old
        Just (new, ())) queue t
   in case result of
        Nothing => False # t
        Just () => True # t

||| Query two queues in one store snapshot.
export
queryQueues : (OrdPSQ k p v -> OrdPSQ k p v -> b)
           -> OrdPSQ1 s region k p v
            -> OrdPSQ1 s region k p v
            -> F1 s (Maybe b)
queryQueues f (MkOrdPSQ1 (MkOrdPSQStore1 ref) i) (MkOrdPSQ1 _ j) t =
  let snapshot # t := read1 ref t
      MkOrdPSQStoreState _ queues = snapshot
   in case (Data.SortedMap.lookup i queues, Data.SortedMap.lookup j queues) of
        (Just x, Just y) => Just (f x y) # t
        _ => Nothing # t

||| Atomically update two distinct queues in one shared store.
||| Failure (including aliased handles) leaves both queues unchanged.
export
updateQueues : (OrdPSQ k p v -> OrdPSQ k p v
              -> Maybe (OrdPSQ k p v, OrdPSQ k p v, b))
            -> OrdPSQ1 s region k p v
            -> OrdPSQ1 s region k p v
            -> F1 s (Maybe b)
updateQueues f (MkOrdPSQ1 (MkOrdPSQStore1 ref) i) (MkOrdPSQ1 _ j) t =
  casupdate1 ref
    (\snapshot@(MkOrdPSQStoreState next queues) =>
      if i == j then (snapshot, Nothing)
      else case (Data.SortedMap.lookup i queues,
                 Data.SortedMap.lookup j queues) of
        (Just x, Just y) =>
          case f x y of
            Nothing => (snapshot, Nothing)
            Just (x', y', result) =>
              let updated = Data.SortedMap.insert j y'
                              (Data.SortedMap.insert i x' queues)
               in (MkOrdPSQStoreState next updated, Just result)
        _ => (snapshot, Nothing)) t
