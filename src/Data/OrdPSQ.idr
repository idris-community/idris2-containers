||| Ordered Priority Search Queue
module Data.OrdPSQ

import public Data.OrdPSQ.Internal

import Data.List
import Data.Maybe

%default total

--------------------------------------------------------------------------------
--          Construction
--------------------------------------------------------------------------------

||| The empty queue. O(1)
export
empty : OrdPSQ k p v
empty = Void

||| Build a queue with one element. O(1)
export
singleton :  k
          -> p
          -> v
          -> OrdPSQ k p v
singleton k p v =
  Winner (MkElem k p v) Start k

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Is the queue empty? O(1)
export
null :  OrdPSQ k p v
     -> Bool
null Void           =
  True
null (Winner _ _ _) =
  False

||| The number of elements in a queue. O(1)
export
size :  OrdPSQ k p v
     -> Nat
size Void            =
  0
size (Winner _ lt _) =
  1 + size' lt

||| The priority and value of a given key, or Nothing
||| if the key is not bound. O(log n)
export
lookup :  Ord k
       => k
       -> OrdPSQ k p v
       -> Maybe (p, v)
lookup key =
  go
  where
    go :  OrdPSQ k p v
       -> Maybe (p, v)
    go t =
      case tourView t of
        Null                   =>
          Nothing
        Single (MkElem k' p v) =>
          case key == k' of
            True  =>
              Just (p, v)
            False =>
              Nothing
        Play tl tr             =>
          case maxKey tl of
            Nothing       =>
              Nothing
            Just maxkeytl =>
              case key <= maxkeytl of
                True  =>
                  go (assert_smaller t tl)
                False =>
                  go (assert_smaller t tr)

||| Check if a key is present in the queue. O(log n)
export
member :  Ord k
       => k
       -> OrdPSQ k p v
       -> Bool
member k =
  isJust . lookup k

||| Is the key not a member of the queue? See also member. O(log n)
export
notMember :  Ord k
          => k
          -> OrdPSQ k p v
          -> Bool
notMember k m =
  not $
    member k m

||| The element with the lowest priority. O(1)
export
findMin :  OrdPSQ k p v
        -> Maybe (k, p, v)
findMin Void                        =
  Nothing
findMin (Winner (MkElem k p v) _ _) =
  Just (k, p, v)

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

||| Insert a new key, priority and value into the queue.
||| If the key is already present in the queue, the associated
||| priority and value are replaced with the supplied priority
||| and value. O(log n)
export
insert :  Ord k
       => Ord p
       => k
       -> p
       -> v
       -> OrdPSQ k p v
       -> Maybe (OrdPSQ k p v)
insert key priority value =
  go
  where
    go :  OrdPSQ k p v
       -> Maybe (OrdPSQ k p v)
    go t =
      case t of
        Void =>
          Just (singleton key priority value)
        Winner (MkElem k' p' v') Start _ =>
          case compare key k' of
            LT =>
              singleton key priority value `play` singleton k' p' v'
            EQ =>
              Just (singleton key priority value)
            GT =>
              singleton k' p' v' `play` singleton key priority value
        Winner e (RLoser _ e' tl m tr) m' =>
          case key <= m of
            True => do
              q <- go (assert_smaller t (Winner e tl m))
              q `play` Winner e' tr m'
            False => do
              q <- go (assert_smaller t (Winner e' tr m'))
              Winner e tl m `play` q
        Winner e (LLoser _ e' tl m tr) m' =>
          case key <= m of
            True => do
              q <- go (assert_smaller t (Winner e' tl m))
              q `play` Winner e tr m'
            False => do
              q <- go (assert_smaller t (Winner e tr m'))
              Winner e' tl m `play` q

--------------------------------------------------------------------------------
--          Traversals
--------------------------------------------------------------------------------

||| Modify every value in the queue. O(n)
export
map :  (k -> p -> v -> w)
    -> OrdPSQ k p v
    -> OrdPSQ k p w
map f =
  goPSQ
  where
    goElem :  Elem k p v
           -> Elem k p w
    goElem (MkElem k p x) =
      MkElem k p (f k p x)
    goLTree :  LTree k p v
            -> LTree k p w
    goLTree Start              =
      Start
    goLTree (LLoser s e l k r) =
      LLoser s (goElem e) (goLTree l) k (goLTree r)
    goLTree (RLoser s e l k r) =
      RLoser s (goElem e) (goLTree l) k (goLTree r)
    goPSQ :  OrdPSQ k p v
          -> OrdPSQ k p w
    goPSQ Void           =
      Void
    goPSQ (Winner e l k) =
      Winner (goElem e) (goLTree l) k

||| Maps a function over the values and priorities of the queue.
||| The function f must be monotonic with respect to the priorities.
||| I.e. if x < y, then fst (f k x v) < fst (f k y v).
||| The precondition is not checked.
||| If f is not monotonic, then the result
||| will be invalid. O(n)
export
unsafeMapMonotonic :  (k -> p -> v -> (q, w))
                   -> OrdPSQ k p v
                   -> OrdPSQ k q w
unsafeMapMonotonic f =
  goPSQ
  where
    goElem :  Elem k p v
           -> Elem k q w
    goElem (MkElem k p x) =
      let (p', x') = f k p x
        in MkElem k p' x'
    goLTree :  LTree k p v
            -> LTree k q w
    goLTree Start              =
      Start
    goLTree (LLoser s e l k r) =
      LLoser s (goElem e) (goLTree l) k (goLTree r)
    goLTree (RLoser s e l k r) =
      RLoser s (goElem e) (goLTree l) k (goLTree r)
    goPSQ :  OrdPSQ k p v
          -> OrdPSQ k q w
    goPSQ Void           =
      Void
    goPSQ (Winner e l k) =
      Winner (goElem e) (goLTree l) k

||| Fold over every key, priority and value in the queue. O(n)
export
fold :  (k -> p -> v -> a -> a)
     -> a
     -> OrdPSQ k p v
     -> a
fold f acc psq =
  case psq of
    Void                        =>
      acc
    (Winner (MkElem k p v) t _) =>
      let acc' = f k p v acc
        in go acc' t
  where
    go :  a
       -> LTree k p v
       -> a
    go acc Start                             =
      acc
    go acc (LLoser _ (MkElem k p v) lt _ rt) =
      go (f k p v (go acc lt)) rt
    go acc (RLoser _ (MkElem k p v) lt _ rt) =
      go (f k p v (go acc lt)) rt

export
foldr :  (a -> b -> b)
      -> b
      -> OrdPSQ k p a
      -> b
foldr f z Void           =
  z
foldr f z (Winner e l _) =
  Prelude.foldr f (Data.OrdPSQ.Internal.LTree.foldr f z l) e

export
foldl :  (b -> a -> b)
      -> b
      -> OrdPSQ k p a
      -> b
foldl f z Void =
  z
foldl f z (Winner e l _) =
  Data.OrdPSQ.Internal.LTree.foldl f (Prelude.foldl f z e) l

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Delete a binding, distinguishing an absent key from an
||| internal balancing failure.
private
deleteViewChecked :  Ord k
                  => Ord p
                  => k
                  -> OrdPSQ k p v
                  -> Maybe (Maybe (p, v), OrdPSQ k p v)
deleteViewChecked k psq =
  case psq of
    Void =>
      Just (Nothing, Void)
    Winner (MkElem k' p v) Start _ =>
      case k == k' of
        True =>
          Just (Just (p, v), empty)
        False =>
          Just (Nothing, psq)
    Winner e (RLoser _ e' tl m tr) m' =>
      case k <= m of
        True => do
          (mbpv, q) <-
            deleteViewChecked k (assert_smaller psq (Winner e tl m))
          case mbpv of
            Nothing =>
              Just (Nothing, psq)
            Just pv => do
              q' <- q `play` Winner e' tr m'
              Just (Just pv, q')
        False => do
          (mbpv, q) <-
            deleteViewChecked k (assert_smaller psq (Winner e' tr m'))
          case mbpv of
            Nothing =>
              Just (Nothing, psq)
            Just pv => do
              q' <- Winner e tl m `play` q
              Just (Just pv, q')
    Winner e (LLoser _ e' tl m tr) m' =>
      case k <= m of
        True => do
          (mbpv, q) <-
            deleteViewChecked k (assert_smaller psq (Winner e' tl m))
          case mbpv of
            Nothing =>
              Just (Nothing, psq)
            Just pv => do
              q' <- q `play` Winner e tr m'
              Just (Just pv, q')
        False => do
          (mbpv, q) <-
            deleteViewChecked k (assert_smaller psq (Winner e tr m'))
          case mbpv of
            Nothing =>
              Just (Nothing, psq)
            Just pv => do
              q' <- Winner e' tl m `play` q
              Just (Just pv, q')

||| Delete a key and its priority and value from the queue.
||| If the key was present, the associated priority and value
||| are returned in addition to the updated queue.
||| Returns Nothing if the key is absent or deletion fails.
||| O(log n)
export
deleteView :  Ord k
           => Ord p
           => k
           -> OrdPSQ k p v
           -> Maybe (p, v, OrdPSQ k p v)
deleteView k psq = do
  (mbpv, q) <- deleteViewChecked k psq
  (p, v)    <- mbpv
  Just (p, v, q)

||| Insert a new key, priority and value into the queue.
||| If the key is already present in the queue,
||| then the evicted priority and value can be found
||| in the first element of the returned tuple.
||| Returns Nothing if insertion fails. O(log n)
export
insertView :  Ord k
           => Ord p
           => k
           -> p
           -> v
           -> OrdPSQ k p v
           -> Maybe (Maybe (p, v), OrdPSQ k p v)
insertView k p x t = do
  t' <- insert k p x t
  Just (lookup k t, t')

private
secondBest :  Ord k
           => Ord p
           => LTree k p v
           -> k
           -> Maybe (OrdPSQ k p v)
secondBest Start _ =
  Just Void
secondBest (LLoser _ e tl m tr) m' = do
  q <- secondBest tr m'
  Winner e tl m `play` q
secondBest (RLoser _ e tl m tr) m' = do
  q <- secondBest tl m
  q `play` Winner e tr m'

||| Retrieve the binding with the least priority, and the
||| rest of the queue stripped of that binding.
||| Returns Nothing if the queue is empty or deletion fails.
||| O(log n)
export
minView :  Ord k
        => Ord p
        => OrdPSQ k p v
        -> Maybe (k, p, v, OrdPSQ k p v)
minView Void =
  Nothing
minView (Winner (MkElem k p v) t m) = do
  q <- secondBest t m
  Just (k, p, v, q)

||| Return a list of elements whose priorities are at most pt,
||| and the rest of the queue stripped of these elements.
||| The returned list of elements can be in any order.
||| Returns Nothing if an internal balancing operation fails.
export covering
atMostView :  Ord k
           => Ord p
           => p
           -> OrdPSQ k p v
           -> Maybe (List (k, p, v), OrdPSQ k p v)
atMostView pt =
  go Nil
  where
    go :  List (k, p, v)
       -> OrdPSQ k p v
       -> Maybe (List (k, p, v), OrdPSQ k p v)
    go acc psq =
      case psq of
        Void =>
          Just (acc, Void)
        Winner e@(MkElem k p v) t m' =>
          case p > pt of
            True =>
              Just (acc, psq)
            False =>
              case t of
                Start =>
                  Just ((k, p, v) :: acc, Void)
                RLoser _ e' tl m tr => do
                  (acc', t') <-
                    go acc (assert_smaller psq (Winner e tl m))
                  (acc'', t'') <-
                    go acc' (assert_smaller psq (Winner e' tr m'))
                  q <- t' `play` t''
                  Just (acc'', q)
                LLoser _ e' tl m tr => do
                  (acc', t') <-
                    go acc (assert_smaller psq (Winner e' tl m))
                  (acc'', t'') <-
                    go acc' (assert_smaller psq (Winner e tr m'))
                  q <- t' `play` t''
                  Just (acc'', q)

--------------------------------------------------------------------------------
--          Delete/Update
--------------------------------------------------------------------------------

||| Delete a key, its priority, and its value from the queue.
||| When the key is not a member of the queue,
||| the original queue is returned.
||| Returns Nothing if deletion fails. O(log n)
export
delete :  Ord k
       => Ord p
       => k
       -> OrdPSQ k p v
       -> Maybe (OrdPSQ k p v)
delete k psq =
  snd <$> deleteViewChecked k psq

||| Delete the binding with the least priority, and return the
||| rest of the queue stripped of that binding.
||| In case the queue is empty, the empty queue is returned again.
||| Returns Nothing if deletion fails. O(log n)
export
deleteMin :  Ord k
          => Ord p
          => OrdPSQ k p v
          -> Maybe (OrdPSQ k p v)
deleteMin Void =
  Just Void
deleteMin (Winner _ t m) =
  secondBest t m

||| The expression alter f k queue alters the value x at k, or
||| absence thereof.
||| alter can be used to insert, delete, or update a value in a queue.
||| It also allows you to calculate an additional value b.
||| Returns Nothing if an internal balancing operation fails.
||| O(log n)
export
alter :  Ord k
      => Ord p
      => (Maybe (p, v) -> (b, Maybe (p, v)))
      -> k
      -> OrdPSQ k p v
      -> Maybe (b, OrdPSQ k p v)
alter f k psq = do
  (mbpv, psq') <- deleteViewChecked k psq
  let (b, mbpv') = f mbpv
  case mbpv' of
    Nothing =>
      Just (b, psq')
    Just (p, v) => do
      q <- insert k p v psq'
      Just (b, q)

||| A variant of alter which works on the element with the minimum
||| priority. Unlike alter, this variant also allows you to change
||| the key of the element.
||| Returns Nothing if an internal balancing operation fails.
||| O(log n)
export
alterMin :  Ord k
         => Ord p
         => (Maybe (k, p, v) -> (b, Maybe (k, p, v)))
         -> OrdPSQ k p v
         -> Maybe (b, OrdPSQ k p v)
alterMin f psq =
  case psq of
    Void => do
      let (b, mbkpv) = f Nothing
      q <- insertMay mbkpv Void
      Just (b, q)
    Winner (MkElem k p v) t m => do
      psq' <- secondBest t m
      let (b, mbkpv) = f (Just (k, p, v))
      q <- insertMay mbkpv psq'
      Just (b, q)
  where
    insertMay :  Maybe (k, p, v)
              -> OrdPSQ k p v
              -> Maybe (OrdPSQ k p v)
    insertMay Nothing psq =
      Just psq
    insertMay (Just (k, p, v)) psq =
      insert k p v psq

--------------------------------------------------------------------------------
--          Conversion
--------------------------------------------------------------------------------

||| Build a queue from a list of (key, priority, value) tuples.
||| If the list contains more than one priority and value for the
||| same key, the last priority and value for the key is retained.
||| Returns Nothing if any insertion fails. O(n * log n)
export
fromList :  Ord k
         => Ord p
         => List (k, p, v)
         -> Maybe (OrdPSQ k p v)
fromList =
  go empty
  where
    go :  OrdPSQ k p v
       -> List (k, p, v)
       -> Maybe (OrdPSQ k p v)
    go q [] =
      Just q
    go q ((k, p, v) :: xs) = do
      q' <- insert k p v q
      go q' xs

||| Convert a queue to a list of (key, priority, value) tuples. O(n)
export
toList :  OrdPSQ k p v
       -> List (k, p, v)
toList psq =
  case psq of
    Void                      =>
      []
    Winner (MkElem k p v) l _ =>
      (k, p, v) :: toListLTree l
  where
    toListLTree :  LTree k p v
                -> List (k, p, v)
    toListLTree lTree =
      case lTree of
        Start                         =>
          []
        LLoser _ (MkElem k p v) l _ r =>
          (k, p, v) :: toListLTree l ++ toListLTree r
        RLoser _ (MkElem k p v) l _ r =>
          (k, p, v) :: toListLTree l ++ toListLTree r

||| Obtain the list of present keys in the queue. O(n)
export
keys :  OrdPSQ k p v
     -> List k
keys t =
  [k | (k, _, _) <- toList t]

--------------------------------------------------------------------------------
--          Interfaces
--------------------------------------------------------------------------------

export
Functor (OrdPSQ k p) where
  map f = map (\_, _, v => f v)

export
Foldable (OrdPSQ k p) where
  foldl f z = Data.OrdPSQ.foldl f z
  foldr f z = Data.OrdPSQ.foldr f z
  null      = Data.OrdPSQ.null

export
Traversable (OrdPSQ k p) where
  traverse _ Void           =
    pure Void
  traverse f (Winner e l k) =
    [| (\e', l' => Winner e' l' k)
         (traverse f e)
         (traverse f l) |]
