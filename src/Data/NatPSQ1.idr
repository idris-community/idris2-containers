||| Linear mutable NatPSQ queues.
module Data.NatPSQ1

import public Data.NatPSQ1.Internal
import Data.NatPSQ
import Data.Linear.Ref1

%hide Prelude.null
%hide Prelude.toList

%default total

||| Run a computation with an abstract store region.
export
withStore : (forall region . NatPSQStore1 s region p v -> F1 s b)
         -> F1 s b
withStore = Data.NatPSQ1.Internal.withStore

||| Run an IO computation with an abstract store region.
export
withStoreIO : (forall region . NatPSQStore1 World region p v -> IO b)
           -> IO b
withStoreIO = Data.NatPSQ1.Internal.withStoreIO

||| Allocate a queue from an immutable snapshot.
export
fromPSQ : NatPSQStore1 s region p v
  -> NatPSQ p v
  -> F1 s (NatPSQ1 s region p v)
fromPSQ = allocateQueue

||| Allocate a queue from an immutable NatPSQ snapshot.
export
fromNatPSQ : NatPSQStore1 s region p v
  -> NatPSQ p v
  -> F1 s (NatPSQ1 s region p v)
fromNatPSQ = fromPSQ

||| Allocate an empty queue.
export
empty : NatPSQStore1 s region p v
  -> F1 s (NatPSQ1 s region p v)
empty store = fromPSQ store Data.NatPSQ.empty

||| Allocate a singleton queue.
export
singleton : Ord p => Nat
  -> p
  -> v
  -> NatPSQStore1 s region p v
  -> F1 s (NatPSQ1 s region p v)
singleton k p v store = fromPSQ store (Data.NatPSQ.singleton k p v)

||| Allocate from a list; later bindings replace earlier ones.
export
fromList : Ord p => List (Nat, p, v)
  -> NatPSQStore1 s region p v
  -> F1 s (NatPSQ1 s region p v)
fromList xs store = fromPSQ store (Data.NatPSQ.fromList xs)

||| Return an immutable snapshot of a queue.
export
freeze : NatPSQ1 s region p v
  -> F1 s (Maybe (NatPSQ p v))
freeze = queryQueue id

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
null : NatPSQ1 s region p v
  -> F1 s (Maybe Bool)
null = queryQueue (Data.NatPSQ.null)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
size : NatPSQ1 s region p v
  -> F1 s (Maybe Nat)
size = queryQueue (Data.NatPSQ.size)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
lookup : Nat
  -> NatPSQ1 s region p v
  -> F1 s (Maybe (Maybe (p, v)))
lookup k = queryQueue (Data.NatPSQ.lookup k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
member : Nat
  -> NatPSQ1 s region p v
  -> F1 s (Maybe Bool)
member k = queryQueue (Data.NatPSQ.member k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
notMember : Nat
  -> NatPSQ1 s region p v
  -> F1 s (Maybe Bool)
notMember k = queryQueue (Data.NatPSQ.notMember k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
findMin : NatPSQ1 s region p v
  -> F1 s (Maybe (Maybe (Nat, p, v)))
findMin = queryQueue (Data.NatPSQ.findMin)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
toList : NatPSQ1 s region p v
  -> F1 s (Maybe (List (Nat, p, v)))
toList = queryQueue (Data.NatPSQ.toList)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
keys : NatPSQ1 s region p v
  -> F1 s (Maybe (List Nat))
keys = queryQueue (Data.NatPSQ.keys)

||| Atomically modify the queue; False means failure.
export
insert : Ord p => Nat
  -> p
  -> v
  -> NatPSQ1 s region p v
  -> F1 s Bool
insert k p v = modifyQueue (\q => Just (Data.NatPSQ.insert k p v q))

||| Atomically modify the queue; False means failure.
export
delete : Ord p => Nat
  -> NatPSQ1 s region p v
  -> F1 s Bool
delete k = modifyQueue (\q => Just (Data.NatPSQ.delete k q))

||| Atomically modify the queue; False means failure.
export
deleteMin : Ord p => NatPSQ1 s region p v
  -> F1 s Bool
deleteMin = modifyQueue (\q => Just (Data.NatPSQ.deleteMin q))

||| Commit the change and return the result of that same CAS.
export
insertView : Ord p => Nat
  -> p
  -> v
  -> NatPSQ1 s region p v
  -> F1 s (Maybe (Maybe (p, v)))
insertView k p v = updateQueue $ \q => do
  let (previous, q') = Data.NatPSQ.insertView k p v q
  Just (q', previous)

||| Commit the change and return the result of that same CAS.
export
alter : Ord p => (Maybe (p, v) -> (b, Maybe (p, v)))
  -> Nat
  -> NatPSQ1 s region p v
  -> F1 s (Maybe b)
alter f k = updateQueue $ \q => do
  let (result, q') = Data.NatPSQ.alter f k q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export
alterMin : Ord p => (Maybe (Nat, p, v) -> (b, Maybe (Nat, p, v)))
  -> NatPSQ1 s region p v
  -> F1 s (Maybe b)
alterMin f = updateQueue $ \q => do
  let (result, q') = Data.NatPSQ.alterMin f q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export
atMostView : Ord p => p
  -> NatPSQ1 s region p v
  -> F1 s (Maybe (List (Nat, p, v)))
atMostView p = updateQueue $ \q => do
  let (items, q') = Data.NatPSQ.atMostView p q
  Just (q', items)

||| Remove a key; inner Nothing means absent, outer Nothing means failure.
export
deleteView : Ord p => Nat
  -> NatPSQ1 s region p v
  -> F1 s (Maybe (Maybe (p, v)))
deleteView k = updateQueue $ \q =>
  case Data.NatPSQ.lookup k q of
    Nothing => Just (q, Nothing)
    Just _ => do
      (p, v, q') <- Data.NatPSQ.deleteView k q
      Just (q', Just (p, v))

||| Remove the minimum; inner Nothing means empty, outer Nothing means failure.
export
minView : Ord p => NatPSQ1 s region p v
  -> F1 s (Maybe (Maybe (Nat, p, v)))
minView = updateQueue $ \q =>
  if Data.NatPSQ.null q then Just (q, Nothing)
  else do
    (k, p, v, q') <- Data.NatPSQ.minView q
    Just (q', Just (k, p, v))

||| Clear the queue atomically.
export
clear : NatPSQ1 s region p v
  -> F1 s Bool
clear = modifyQueue (const (Just Data.NatPSQ.empty))

||| Swap distinct queues atomically; identical handles are rejected.
export
swap : NatPSQ1 s region p v
  -> NatPSQ1 s region p v
  -> F1 s (Maybe ())
swap = updateQueues (\x, y => Just (y, x, ()))

||| Move a binding atomically, replacing any destination binding.
export
transfer : Ord p => Nat
  -> NatPSQ1 s region p v
  -> NatPSQ1 s region p v
  -> F1 s (Maybe Bool)
transfer k = updateQueues $ \src, dest =>
  case Data.NatPSQ.lookup k src of
    Nothing => Just (src, dest, False)
    Just (p, v) => do
      let src' = Data.NatPSQ.delete k src
      let dest' = Data.NatPSQ.insert k p v dest
      Just (src', dest', True)

||| Map a source snapshot into a newly allocated destination queue.
export
map : NatPSQStore1 s destRegion p w
  -> (v -> w)
  -> NatPSQ1 s region p v
  -> F1 s (Maybe (NatPSQ1 s destRegion p w))
map dest f src t =
  let result # t := freeze src t
   in case result of
        Nothing => Nothing # t
        Just q =>
          let handle # t := fromPSQ dest (Data.NatPSQ.map f q) t
           in Just handle # t

||| Fold a single immutable snapshot.
export
fold : (Nat -> p -> v -> b -> b)
  -> b
  -> NatPSQ1 s region p v
  -> F1 s (Maybe b)
fold f z = queryQueue (Data.NatPSQ.fold f z)

||| Fold a single immutable snapshot.
export
foldl : (b -> v -> b)
  -> b
  -> NatPSQ1 s region p v
  -> F1 s (Maybe b)
foldl f z = queryQueue (Data.NatPSQ.foldl f z)

||| Fold a single immutable snapshot.
export
foldr : (v -> b -> b)
  -> b
  -> NatPSQ1 s region p v
  -> F1 s (Maybe b)
foldr f z = queryQueue (Data.NatPSQ.foldr f z)

||| Atomically transform values without changing keys or priorities.
export
mapInPlace : (v -> v)
          -> NatPSQ1 s region p v
          -> F1 s Bool
mapInPlace f = modifyQueue (Just . Data.NatPSQ.map f)
