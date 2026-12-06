||| Atomic store and opaque handles for linear HashPSQ queues.
module Data.HashPSQ1.Internal

import Data.HashPSQ
import Data.SortedMap
import Data.Linear.Ref1

%default total

private
record HashPSQStoreState k p v where
  constructor MkHashPSQStoreState
  nextid : Nat
  queues : SortedMap Nat (HashPSQ k p v)

||| One atomic store; its allocation counter never reuses identifiers.
export
data HashPSQStore1 : (s : Type) -> (region : Type) ->
                 (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkHashPSQStore1 : Ref s (HashPSQStoreState k p v)
              -> HashPSQStore1 s region k p v

||| Opaque store-local handle. The state token, not the handle, is linear.
export
data HashPSQ1 : (s : Type) -> (region : Type) ->
             (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkHashPSQ1 : HashPSQStore1 s region k p v -> Nat -> HashPSQ1 s region k p v

private
newStore : F1 s (HashPSQStore1 s region k p v)
newStore t =
  let ref # t := ref1 (MkHashPSQStoreState 0 Data.SortedMap.empty) t
   in MkHashPSQStore1 ref # t

||| Introduce a fresh abstract store region.
export
withStore : (forall region . HashPSQStore1 s region k p v -> F1 s b)
         -> F1 s b
withStore f t =
  let store # t := newStore {region = ()} t
   in f store t

||| Introduce a store for concurrent IO computations.
export
withStoreIO : (forall region . HashPSQStore1 World region k p v -> IO b)
           -> IO b
withStoreIO f = do
  store <- runIO (newStore {region = ()})
  f store

||| Allocate an identifier and its queue in one CAS operation.
export
allocateQueue : HashPSQStore1 s region k p v -> HashPSQ k p v
             -> F1 s (HashPSQ1 s region k p v)
allocateQueue store@(MkHashPSQStore1 ref) value t =
  casupdate1 ref
    (\(MkHashPSQStoreState i queues) =>
      ( MkHashPSQStoreState (S i) (Data.SortedMap.insert i value queues)
      , MkHashPSQ1 store i
      )) t

||| Read one immutable snapshot. Nothing means an invalid handle.
export
queryQueue : (HashPSQ k p v -> b) -> HashPSQ1 s region k p v -> F1 s (Maybe b)
queryQueue f (MkHashPSQ1 (MkHashPSQStore1 ref) i) t =
  let snapshot # t := read1 ref t
      MkHashPSQStoreState _ queues = snapshot
   in (f <$> Data.SortedMap.lookup i queues) # t

||| Commit a new queue and return its associated result atomically.
||| A failed callback leaves the entire store unchanged.
||| Callbacks must be pure: CAS contention may cause reevaluation.
export
updateQueue : (HashPSQ k p v -> Maybe (HashPSQ k p v, b))
           -> HashPSQ1 s region k p v -> F1 s (Maybe b)
updateQueue f (MkHashPSQ1 (MkHashPSQStore1 ref) i) t =
  casupdate1 ref
    (\snapshot@(MkHashPSQStoreState next queues) =>
      case Data.SortedMap.lookup i queues of
        Nothing => (snapshot, Nothing)
        Just old =>
          case f old of
            Nothing => (snapshot, Nothing)
            Just (new, result) =>
              ( MkHashPSQStoreState next (Data.SortedMap.insert i new queues)
              , Just result
              )) t

||| Atomically modify a queue; False means failure, not a missing key.
export
modifyQueue : (HashPSQ k p v -> Maybe (HashPSQ k p v))
           -> HashPSQ1 s region k p v -> F1 s Bool
modifyQueue f queue t =
  let result # t := updateQueue (\old => do
        new <- f old
        Just (new, ())) queue t
   in case result of
        Nothing => False # t
        Just () => True # t

||| Query two queues in one store snapshot.
export
queryQueues : (HashPSQ k p v -> HashPSQ k p v -> b)
           -> HashPSQ1 s region k p v
            -> HashPSQ1 s region k p v
            -> F1 s (Maybe b)
queryQueues f (MkHashPSQ1 (MkHashPSQStore1 ref) i) (MkHashPSQ1 _ j) t =
  let snapshot # t := read1 ref t
      MkHashPSQStoreState _ queues = snapshot
   in case (Data.SortedMap.lookup i queues, Data.SortedMap.lookup j queues) of
        (Just x, Just y) => Just (f x y) # t
        _ => Nothing # t

||| Atomically update two distinct queues in one shared store.
||| Failure (including aliased handles) leaves both queues unchanged.
export
updateQueues : (HashPSQ k p v -> HashPSQ k p v
              -> Maybe (HashPSQ k p v, HashPSQ k p v, b))
            -> HashPSQ1 s region k p v
            -> HashPSQ1 s region k p v
            -> F1 s (Maybe b)
updateQueues f (MkHashPSQ1 (MkHashPSQStore1 ref) i) (MkHashPSQ1 _ j) t =
  casupdate1 ref
    (\snapshot@(MkHashPSQStoreState next queues) =>
      if i == j then (snapshot, Nothing)
      else case (Data.SortedMap.lookup i queues,
                 Data.SortedMap.lookup j queues) of
        (Just x, Just y) =>
          case f x y of
            Nothing => (snapshot, Nothing)
            Just (x', y', result) =>
              let updated = Data.SortedMap.insert j y'
                              (Data.SortedMap.insert i x' queues)
               in (MkHashPSQStoreState next updated, Just result)
        _ => (snapshot, Nothing)) t
