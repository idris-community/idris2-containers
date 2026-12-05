||| Hash Priority Search Queue
module Data.HashPSQ

import public Data.HashPSQ.Internal
import public Data.NatPSQ
import public Data.NatPSQ.Internal
import public Data.OrdPSQ

import Data.List
import Data.Hashable
import Data.Maybe

%default total

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

private
ins :  Eq k
    => Ord k
    => Ord p
    => k
    -> p
    -> v
    -> Maybe (p, Bucket k p v)
    -> Maybe (p, Bucket k p v)
ins k p v Nothing =
  Just (p, MkBucket k v OrdPSQ.empty)
ins k p v (Just (p', MkBucket k' v' os)) =
  case k' == k of
    True =>
      mkBucket k p v os
    False =>
      case p' < p || (p == p' && k' < k) of
        True => do
          os' <- OrdPSQ.insert k p v os
          Just (p', MkBucket k' v' os')
        False => do
          os'  <- OrdPSQ.delete k os
          os'' <- OrdPSQ.insert k' p' v' os'
          Just (p, MkBucket k v os'')

||| Insert a new key, priority and value into the queue.
||| If the key is already present, its priority and value
||| are replaced with the supplied priority and value.
||| Returns Nothing if insertion fails.
export
insert :  Hashable k
       => Ord k
       => Ord p
       => k
       -> p
       -> v
       -> HashPSQ k p v
       -> Maybe (HashPSQ k p v)
insert k p v (MkHashPSQ npsq) =
  let h : Nat = cast (hash k)
   in case NatPSQ.deleteView h npsq of
        Nothing => do
          (bp, bucket) <- ins k p v Nothing
          Just (MkHashPSQ
            (NatPSQ.unsafeInsertNew h bp bucket npsq))
        Just (bp, bucket, npsq') => do
          (bp', bucket') <- ins k p v (Just (bp, bucket))
          Just (MkHashPSQ
            (NatPSQ.unsafeInsertNew h bp' bucket' npsq'))

--------------------------------------------------------------------------------
--          Construction
--------------------------------------------------------------------------------

||| The empty queue. O(1)
export
empty : HashPSQ k p v
empty =
  MkHashPSQ NatPSQ.empty

||| Build a queue with one element. O(1)
export
singleton :  Hashable k
          => Ord k
          => Ord p
          => k
          -> p
          -> v
          -> HashPSQ k p v
singleton k p v =
  MkHashPSQ
    (NatPSQ.singleton
      (cast $ hash k)
      p
      (MkBucket k v OrdPSQ.empty))

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Is the queue empty? O(1)
export
null :  HashPSQ k p v
     -> Bool
null (MkHashPSQ npsq) =
  NatPSQ.null npsq

||| The number of elements in a queue. O(n)
export
size :  HashPSQ k p v
     -> Nat
size (MkHashPSQ npsq) =
  NatPSQ.fold (\_, _, (MkBucket _ _ opsq), acc => 1 + OrdPSQ.size opsq + acc)
              0
              npsq

||| The priority and value of a given key, or Nothing if the
||| key is not bound. O(min(n ,W))
export
lookup :  Hashable k
       => Ord k
       => Ord p
       => k
       -> HashPSQ k p v
       -> Maybe (p, v)
lookup k (MkHashPSQ npsq) =
  let nsq' = NatPSQ.lookup (cast $ hash k) npsq
    in case nsq' of
         Nothing                      =>
           Nothing
         Just (p0, MkBucket k0 v0 os) =>
           case k0 == k of
             True  =>
               Just (p0, v0)
             False =>
               OrdPSQ.lookup k os

||| Check if a key is present in the queue. O(min(n, W))
export
member :  Hashable k
       => Ord k
       => Ord p
       => k
       -> HashPSQ k p v
       -> Bool
member k =
  isJust . lookup k

||| Is the key not a member of the queue? See also member. O(log n)
export
notMember :  Hashable k
          => Ord k
          => Ord p
          => k
          -> HashPSQ k p v
          -> Bool
notMember k m =
  not $
    member k m

||| The element with the lowest priority. O(1)
export
findMin :  Hashable k
        => Ord k
        => Ord p
        => HashPSQ k p v
        -> Maybe (k, p, v)
findMin (MkHashPSQ npsq) =
  case NatPSQ.findMin npsq of
    Nothing                     =>
      Nothing
    Just (_, p, MkBucket k x _) =>
      Just (k, p, x)

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Convert a collision queue into an optional bucket,
||| distinguishing an empty queue from a balancing failure.
private
toBucketChecked :  Ord k
                => Ord p
                => OrdPSQ k p v
                -> Maybe (Maybe (p, Bucket k p v))
toBucketChecked opsq =
  case OrdPSQ.null opsq of
    True =>
      Just Nothing
    False =>
      Just <$> toBucket opsq

private
deleteV :  Eq k
        => Ord k
        => Ord p
        => k
        -> Maybe (p, Bucket k p v)
        -> Maybe (Maybe (p, v), Maybe (p, Bucket k p v))
deleteV _ Nothing =
  Just (Nothing, Nothing)
deleteV k (Just (p, MkBucket bk bx opsq)) =
  case k == bk of
    True => do
      bucket <- toBucketChecked opsq
      Just (Just (p, bx), bucket)
    False =>
      case OrdPSQ.lookup k opsq of
        Nothing =>
          Just (Nothing, Just (p, MkBucket bk bx opsq))
        Just (p', x') => do
          opsq' <- OrdPSQ.delete k opsq
          Just (Just (p', x'), Just (p, MkBucket bk bx opsq'))

private
deleteViewChecked :  Hashable k
                  => Ord k
                  => Ord p
                  => k
                  -> HashPSQ k p v
                  -> Maybe (Maybe (p, v), HashPSQ k p v)
deleteViewChecked k (MkHashPSQ npsq) =
  let h : Nat = cast (hash k)
   in case NatPSQ.deleteView h npsq of
        Nothing =>
          Just (Nothing, MkHashPSQ npsq)
        Just (p, bucket, npsq') => do
          (mbpv, mbbucket) <- deleteV k (Just (p, bucket))
          case mbpv of
            Nothing =>
              Just (Nothing, MkHashPSQ npsq)
            Just pv =>
              case mbbucket of
                Nothing =>
                  Just (Just pv, MkHashPSQ npsq')
                Just (bp, bucket') =>
                  Just (Just pv, MkHashPSQ
                    (NatPSQ.unsafeInsertNew h bp bucket' npsq'))

||| Delete a key and its priority and value from the queue.
||| If the key was present, its associated priority and value
||| are returned in addition to the updated queue.
||| Returns Nothing if the key is absent or deletion fails.
export
deleteView :  Hashable k
           => Ord k
           => Ord p
           => k
           -> HashPSQ k p v
           -> Maybe (p, v, HashPSQ k p v)
deleteView k psq = do
  (mbpv, psq') <- deleteViewChecked k psq
  (p, v) <- mbpv
  Just (p, v, psq')

||| Insert a new key, priority and value into the queue.
||| If the key is already present, the evicted priority and
||| value are returned alongside the updated queue.
||| Returns Nothing if insertion fails.
export
insertView :  Hashable k
           => Ord k
           => Ord p
           => k
           -> p
           -> v
           -> HashPSQ k p v
           -> Maybe (Maybe (p, v), HashPSQ k p v)
insertView k p x t = do
  t' <- insert k p x t
  Just (Data.HashPSQ.lookup k t, t')

private
minV :  Ord k
     => Ord p
     => Maybe (a, b, Bucket k p v)
     -> (Maybe (k, b, v), Maybe (a, p, Bucket k p v))
minV Nothing                        =
  (Nothing, Nothing)
minV (Just (h, p, MkBucket k x os)) =
  case OrdPSQ.minView os of
    Nothing                =>
      (Just (k, p, x), Nothing)
    Just (k', p', x', os') =>
      (Just (k, p, x), Just (h, p', MkBucket k' x' os'))

||| Retrieve the binding with the least priority, and the
||| rest of the queue stripped of that binding.
||| Returns Nothing if the queue is empty or deletion fails.
export
minView :  Hashable k
        => Ord k
        => Ord p
        => HashPSQ k p v
        -> Maybe (k, p, v, HashPSQ k p v)
minView (MkHashPSQ npsq) = do
  (h, p, MkBucket k x os, npsq') <- NatPSQ.minView npsq
  mbbucket <- toBucketChecked os
  case mbbucket of
    Nothing =>
      Just (k, p, x, MkHashPSQ npsq')
    Just (bp, bucket) =>
      Just (k, p, x, MkHashPSQ
        (NatPSQ.unsafeInsertNew h bp bucket npsq'))

||| Return a list of elements whose priorities are at most pt,
||| and the rest of the queue stripped of these elements.
||| The returned list of elements can be in any order.
||| Returns Nothing if an internal operation fails.
export covering
atMostView :  Hashable k
           => Ord k
           => Ord p
           => p
           -> HashPSQ k p v
           -> Maybe (List (k, p, v), HashPSQ k p v)
atMostView pt (MkHashPSQ t0) = do
  let (buckets, t1) = NatPSQ.atMostView pt t0
  (returns, reinserts) <- go Nil Nil buckets
  let t2 = foldl
             (\t, (h, p, b) =>
                NatPSQ.unsafeInsertNew h p b t)
             t1
             reinserts
  Just (returns, MkHashPSQ t2)
  where
    go :  List (k, p, v)
       -> List (Nat, p, Bucket k p v)
       -> List (Nat, p, Bucket k p v)
       -> Maybe (List (k, p, v),
                 List (Nat, p, Bucket k p v))
    go rets reins [] =
      Just (rets, reins)
    go rets reins ((h, p, MkBucket k v opsq) :: bs) = do
      (elems, opsq') <- OrdPSQ.atMostView pt opsq
      mbbucket <- toBucketChecked opsq'
      let rets' = (k, p, v) :: elems ++ rets
      case mbbucket of
        Nothing =>
          go rets' reins bs
        Just (p', b) =>
          go rets' ((h, p', b) :: reins) bs

--------------------------------------------------------------------------------
--          Delete
--------------------------------------------------------------------------------

||| Delete a key, its priority, and its value from the queue.
||| When the key is not a member of the queue,
||| the original queue is returned.
||| Returns Nothing if deletion fails.
export
delete :  Hashable k
       => Ord k
       => Ord p
       => k
       -> HashPSQ k p v
       -> Maybe (HashPSQ k p v)
delete k psq =
  snd <$> deleteViewChecked k psq

||| Delete the binding with the least priority, and return the
||| rest of the queue stripped of that binding.
||| In case the queue is empty, the empty queue is returned again.
||| Returns Nothing if deletion fails.
export
deleteMin :  Hashable k
          => Ord k
          => Ord p
          => HashPSQ k p v
          -> Maybe (HashPSQ k p v)
deleteMin t =
  case Data.HashPSQ.null t of
    True =>
      Just t
    False => do
      (_, _, _, t') <- minView t
      Just t'

--------------------------------------------------------------------------------
--          Alter
--------------------------------------------------------------------------------

||| The expression alter f k queue alters the value x at k,
||| or absence thereof.
||| alter can be used to insert, delete, or update a value
||| in a queue.
||| It also allows you to calculate an additional value b.
||| Returns Nothing if an internal operation fails.
export
alter :  Hashable k
      => Ord k
      => Ord p
      => (Maybe (p, v) -> (b, Maybe (p, v)))
      -> k
      -> HashPSQ k p v
      -> Maybe (b, HashPSQ k p v)
alter f k psq = do
  (mbpv, psq') <- deleteViewChecked k psq
  let (b, mbpv') = f mbpv
  case mbpv' of
    Nothing =>
      Just (b, psq')
    Just (p, v) => do
      psq'' <- insert k p v psq'
      Just (b, psq'')

||| A variant of alter which works on the element with the
||| minimum priority.
||| Unlike alter, this variant also allows you to change
||| the key of the element.
||| Returns Nothing if an internal operation fails.
export
alterMin :  Hashable k
         => Ord k
         => Ord p
         => (Maybe (k, p, v) -> (b, Maybe (k, p, v)))
         -> HashPSQ k p v
         -> Maybe (b, HashPSQ k p v)
alterMin f t0 =
  case Data.HashPSQ.null t0 of
    True =>
      apply Nothing t0
    False => do
      (k, p, v, t) <- minView t0
      apply (Just (k, p, v)) t
  where
    apply :  Maybe (k, p, v)
          -> HashPSQ k p v
          -> Maybe (b, HashPSQ k p v)
    apply mbkpv t =
      let (b, mbkpv') = f mbkpv
       in case mbkpv' of
            Nothing =>
              Just (b, t)
            Just (k, p, v) => do
              t' <- insert k p v t
              Just (b, t')

--------------------------------------------------------------------------------
--          Traversal
--------------------------------------------------------------------------------

||| Modify every value in the queue. O(n)
export
map :  (v -> w)
    -> HashPSQ k p v
    -> HashPSQ k p w
map f (MkHashPSQ npsq) =
  MkHashPSQ (NatPSQ.map mapBucket npsq)
  where
    mapBucket :  Bucket k p v
              -> Bucket k p w
    mapBucket (MkBucket k v opsq) =
      MkBucket k (f v) (OrdPSQ.map (\k', p', v' => f v') opsq)

--------------------------------------------------------------------------------
--          Conversion
--------------------------------------------------------------------------------

||| Build a queue from a list of (key, priority, value) tuples.
||| If the list contains more than one priority and value for the
||| same key, the last priority and value for the key is retained.
||| Returns Nothing if any insertion fails.
export
fromList :  Hashable k
         => Ord k
         => Ord p
         => List (k, p, v)
         -> Maybe (HashPSQ k p v)
fromList =
  go empty
  where
    go :  HashPSQ k p v
       -> List (k, p, v)
       -> Maybe (HashPSQ k p v)
    go q [] =
      Just q
    go q ((k, p, v) :: xs) = do
      q' <- insert k p v q
      go q' xs

||| Convert a queue to a list of (key, priority, value) tuples. The
||| order of the list is not specified. O(n)
export
toList :  Hashable k
       => Ord k
       => Ord p
       => HashPSQ k p v
       -> List (k, p, v)
toList (MkHashPSQ npsq) =
    [ (k', p', x')
    | (_, p, (MkBucket k x opsq)) <- NatPSQ.toList npsq
    , (k', p', x')                <- (k, p, x) :: OrdPSQ.toList opsq
    ]

||| Obtain the list of present keys in the queue. O(n)
export
keys :  Hashable k
     => Ord k
     => Ord p
     => HashPSQ k p v
     -> List k
keys t =
  [k | (k, _, _) <- toList t]

--------------------------------------------------------------------------------
--          Interfaces
--------------------------------------------------------------------------------

export
Functor (HashPSQ k p) where
  map = Data.HashPSQ.map
