||| Linear mutable OrdPSQ queues.
module Data.OrdPSQ1

import public Data.OrdPSQ1.Internal
import Data.OrdPSQ
import Data.Linear.Ref1

%hide Prelude.null
%hide Prelude.toList

%default total

||| Run a computation with an abstract store region.
export
withStore : (forall region . OrdPSQStore1 s region k p v -> F1 s b)
         -> F1 s b
withStore = Data.OrdPSQ1.Internal.withStore

||| Run an IO computation with an abstract store region.
export
withStoreIO : (forall region . OrdPSQStore1 World region k p v -> IO b)
           -> IO b
withStoreIO = Data.OrdPSQ1.Internal.withStoreIO

||| Allocate a queue from an immutable snapshot.
export
fromPSQ : OrdPSQStore1 s region k p v
  -> OrdPSQ k p v
  -> F1 s (OrdPSQ1 s region k p v)
fromPSQ = allocateQueue

||| Allocate a queue from an immutable OrdPSQ snapshot.
export
fromOrdPSQ : OrdPSQStore1 s region k p v
  -> OrdPSQ k p v
  -> F1 s (OrdPSQ1 s region k p v)
fromOrdPSQ = fromPSQ

||| Allocate an empty queue.
export
empty : OrdPSQStore1 s region k p v
  -> F1 s (OrdPSQ1 s region k p v)
empty store = fromPSQ store Data.OrdPSQ.empty

||| Allocate a singleton queue.
export
singleton : k
  -> p
  -> v
  -> OrdPSQStore1 s region k p v
  -> F1 s (OrdPSQ1 s region k p v)
singleton k p v store = fromPSQ store (Data.OrdPSQ.singleton k p v)

||| Allocate only after successful construction; failure consumes no ID.
export
fromList : Ord k => Ord p => List (k, p, v)
  -> OrdPSQStore1 s region k p v
  -> F1 s (Maybe (OrdPSQ1 s region k p v))
fromList xs store t =
  case Data.OrdPSQ.fromList xs of
    Nothing => Nothing # t
    Just q =>
      let handle # t := fromPSQ store q t
       in Just handle # t

||| Return an immutable snapshot of a queue.
export
freeze : OrdPSQ1 s region k p v
  -> F1 s (Maybe (OrdPSQ k p v))
freeze = queryQueue id

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
null : OrdPSQ1 s region k p v
  -> F1 s (Maybe Bool)
null = queryQueue (Data.OrdPSQ.null)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
size : OrdPSQ1 s region k p v
  -> F1 s (Maybe Nat)
size = queryQueue (Data.OrdPSQ.size)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
lookup : Ord k => k
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
lookup k = queryQueue (Data.OrdPSQ.lookup k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
member : Ord k => k
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe Bool)
member k = queryQueue (Data.OrdPSQ.member k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
notMember : Ord k => k
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe Bool)
notMember k = queryQueue (Data.OrdPSQ.notMember k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
findMin : OrdPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (k, p, v)))
findMin = queryQueue (Data.OrdPSQ.findMin)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
toList : OrdPSQ1 s region k p v
  -> F1 s (Maybe (List (k, p, v)))
toList = queryQueue (Data.OrdPSQ.toList)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
keys : OrdPSQ1 s region k p v
  -> F1 s (Maybe (List k))
keys = queryQueue (Data.OrdPSQ.keys)

||| Atomically modify the queue; False means failure.
export
insert : Ord k => Ord p => k
  -> p
  -> v
  -> OrdPSQ1 s region k p v
  -> F1 s Bool
insert k p v = modifyQueue (\q => Data.OrdPSQ.insert k p v q)

||| Atomically modify the queue; False means failure.
export
delete : Ord k => Ord p => k
  -> OrdPSQ1 s region k p v
  -> F1 s Bool
delete k = modifyQueue (\q => Data.OrdPSQ.delete k q)

||| Atomically modify the queue; False means failure.
export
deleteMin : Ord k => Ord p => OrdPSQ1 s region k p v
  -> F1 s Bool
deleteMin = modifyQueue (\q => Data.OrdPSQ.deleteMin q)

||| Commit the change and return the result of that same CAS.
export
insertView : Ord k => Ord p => k
  -> p
  -> v
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
insertView k p v = updateQueue $ \q => do
  (previous, q') <- Data.OrdPSQ.insertView k p v q
  Just (q', previous)

||| Commit the change and return the result of that same CAS.
export
alter : Ord k => Ord p => (Maybe (p, v) -> (b, Maybe (p, v)))
  -> k
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe b)
alter f k = updateQueue $ \q => do
  (result, q') <- Data.OrdPSQ.alter f k q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export
alterMin : Ord k => Ord p => (Maybe (k, p, v) -> (b, Maybe (k, p, v)))
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe b)
alterMin f = updateQueue $ \q => do
  (result, q') <- Data.OrdPSQ.alterMin f q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export covering
atMostView : Ord k => Ord p => p
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe (List (k, p, v)))
atMostView p = updateQueue $ \q => do
  (items, q') <- Data.OrdPSQ.atMostView p q
  Just (q', items)

||| Remove a key; inner Nothing means absent, outer Nothing means failure.
export
deleteView : Ord k => Ord p => k
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
deleteView k = updateQueue $ \q =>
  case Data.OrdPSQ.lookup k q of
    Nothing => Just (q, Nothing)
    Just _ => do
      (p, v, q') <- Data.OrdPSQ.deleteView k q
      Just (q', Just (p, v))

||| Remove the minimum; inner Nothing means empty, outer Nothing means failure.
export
minView : Ord k => Ord p => OrdPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (k, p, v)))
minView = updateQueue $ \q =>
  if Data.OrdPSQ.null q then Just (q, Nothing)
  else do
    (k, p, v, q') <- Data.OrdPSQ.minView q
    Just (q', Just (k, p, v))

||| Clear the queue atomically.
export
clear : OrdPSQ1 s region k p v
  -> F1 s Bool
clear = modifyQueue (const (Just Data.OrdPSQ.empty))

||| Swap distinct queues atomically; identical handles are rejected.
export
swap : OrdPSQ1 s region k p v
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe ())
swap = updateQueues (\x, y => Just (y, x, ()))

||| Move a binding atomically, replacing any destination binding.
export
transfer : Ord k => Ord p => k
  -> OrdPSQ1 s region k p v
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe Bool)
transfer k = updateQueues $ \src, dest =>
  case Data.OrdPSQ.lookup k src of
    Nothing => Just (src, dest, False)
    Just (p, v) => do
      src' <- Data.OrdPSQ.delete k src
      dest' <- Data.OrdPSQ.insert k p v dest
      Just (src', dest', True)

||| Map a source snapshot into a newly allocated destination queue.
export
map : OrdPSQStore1 s destRegion k p w
  -> (k -> p -> v -> w)
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe (OrdPSQ1 s destRegion k p w))
map dest f src t =
  let result # t := freeze src t
   in case result of
        Nothing => Nothing # t
        Just q =>
          let handle # t := fromPSQ dest (Data.OrdPSQ.map f q) t
           in Just handle # t

||| Fold a single immutable snapshot.
export
fold : (k -> p -> v -> b -> b)
  -> b
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe b)
fold f z = queryQueue (Data.OrdPSQ.fold f z)

||| Fold a single immutable snapshot.
export
foldl : (b -> v -> b)
  -> b
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe b)
foldl f z = queryQueue (Data.OrdPSQ.foldl f z)

||| Fold a single immutable snapshot.
export
foldr : (v -> b -> b)
  -> b
  -> OrdPSQ1 s region k p v
  -> F1 s (Maybe b)
foldr f z = queryQueue (Data.OrdPSQ.foldr f z)

||| Atomically transform values without changing keys or priorities.
export
mapInPlace : (k -> p -> v -> v)
          -> OrdPSQ1 s region k p v
          -> F1 s Bool
mapInPlace f = modifyQueue (Just . Data.OrdPSQ.map f)
