||| Finite Sets
module Data.Set

import public Data.Set.Internal

import Data.Bits
import Data.List

%hide Prelude.null
%hide Prelude.toList

%default total

--------------------------------------------------------------------------------
--          Creating Sets
--------------------------------------------------------------------------------

||| The empty set. O(1)
export
empty : Set a
empty = Tip

--------------------------------------------------------------------------------
--          Folds
--------------------------------------------------------------------------------

||| Fold the values in the set using the given left-associative binary operator. O(n)
export
foldl :  (a -> b -> a)
      -> a
      -> Set b
      -> a
foldl f z Tip           =
  z
foldl f z (Bin _ x l r) =
  foldl f (f (foldl f z l) x) r

||| Fold the values in the set using the given right-associative binary operator. O(n)
export
foldr :  (a -> b -> b)
      -> b
      -> Set a
      -> b
foldr f z Tip           =
  z
foldr f z (Bin _ x l r) =
  foldr f (f x (foldr f z r)) l

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

||| Insert an element in a set.
||| If the set already contains an element equal to the given value,
||| it is replaced with the new value.
||| Returns Nothing if balancing fails.
export
insert :  Ord a
       => a
       -> Set a
       -> Maybe (Set a)
insert x0 s =
  go x0 x0 s
  where
    go :  a
       -> a
       -> Set a
       -> Maybe (Set a)
    go orig _ Tip =
      Just (singleton orig)
    go orig x t@(Bin sz y l r) =
      case compare x y of
        LT => do
          l' <- go orig x l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceL y l' r
        GT => do
          r' <- go orig x r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceR y l r'
        EQ =>
          case orig == y of
            True  =>
              Just t
            False =>
              Just (Bin sz orig l r)

private
insertR :  Ord a
        => a
        -> Set a
        -> Maybe (Set a)
insertR x0 s =
  go x0 x0 s
  where
    go :  a
       -> a
       -> Set a
       -> Maybe (Set a)
    go orig _ Tip =
      Just (singleton orig)
    go orig x t@(Bin _ y l r) =
      case compare x y of
        LT => do
          l' <- go orig x l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceL y l' r
        GT => do
          r' <- go orig x r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceR y l r'
        EQ =>
          Just t

--------------------------------------------------------------------------------
--          Deletion
--------------------------------------------------------------------------------

||| Delete an element from a set.
||| When the element is not a member of the set,
||| the original set is returned.
||| Returns Nothing if balancing fails.
export
delete :  Ord a
       => a
       -> Set a
       -> Maybe (Set a)
delete =
  go
  where
    go :  a
       -> Set a
       -> Maybe (Set a)
    go _ Tip =
      Just Tip
    go x t@(Bin _ y l r) =
      case compare x y of
        LT => do
          l' <- go x l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceR y l' r
        GT => do
          r' <- go x r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceL y l r'
        EQ =>
          glue l r

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Is the element in the set? O(log n)
export
member :  Ord a
       => a
       -> Set a
       -> Bool
member _ Tip           =
  False
member x (Bin _ y l r) =
  case compare x y of
    LT =>
      member x l
    GT =>
      member x r
    EQ =>
      True

||| Is the element not in the set? O(log n)
export
notMember :  Ord a
          => a
          -> Set a
          -> Bool
notMember k m =
  not $ member k m

||| Find largest element smaller than the given one. O(log n)
export
lookupLT :  Ord a
         => a
         -> Set a
         -> Maybe a
lookupLT =
  goNothing
  where
    goJust :  a
           -> a
           -> Set a
           -> Maybe a
    goJust _ best Tip           =
      Just best
    goJust x best (Bin _ y l r) =
      case x <= y of
        True  =>
          goJust x best l
        False =>
          goJust x y r
    goNothing :  a
              -> Set a
              -> Maybe a
    goNothing _ Tip           =
      Nothing
    goNothing x (Bin _ y l r) =
      case x <= y of
        True  =>
          goNothing x l
        False =>
          goJust x y r

||| Find smallest element greater than the given one. O(log n)
export
lookupGT :  Ord a
         => a
         -> Set a
         -> Maybe a
lookupGT =
  goNothing
  where
    goJust :  a
           -> a
           -> Set a
           -> Maybe a
    goJust _ best Tip           =
      Just best
    goJust x best (Bin _ y l r) =
      case x < y of
        True  =>
          goJust x y l
        False =>
          goJust x best r
    goNothing :  a
              -> Set a
              -> Maybe a
    goNothing _ Tip           =
      Nothing
    goNothing x (Bin _ y l r) =
      case x < y of
        True  =>
          goJust x y l
        False =>
          goNothing x r

||| Find the largest element smaller or equal to the given one. O(log n)
export
lookupLE :  Ord a
         => a
         -> Set a
         -> Maybe a
lookupLE =
  goNothing
  where
    goJust :  a
           -> a
           -> Set a
           -> Maybe a
    goJust _ best Tip           =
      Just best
    goJust x best (Bin _ y l r) =
      case compare x y of
        LT =>
          goJust x best l
        EQ =>
          Just y
        GT =>
          goJust x y r
    goNothing :  a
              -> Set a
              -> Maybe a
    goNothing _ Tip           =
      Nothing
    goNothing x (Bin _ y l r) =
      case compare x y of
        LT =>
          goNothing x l
        EQ =>
          Just y
        GT =>
          goJust x y r

||| Find the smallest element greater or equal to the given one. O(log n)
export
lookupGE :  Ord a
         => a
         -> Set a
         -> Maybe a
lookupGE =
  goNothing
  where
    goJust :  a
           -> a
           -> Set a
           -> Maybe a
    goJust _ best Tip           =
      Just best
    goJust x best (Bin _ y l r) =
      case compare x y of
        LT =>
          goJust x y l
        EQ =>
          Just y
        GT =>
          goJust x best r
    goNothing :  a
              -> Set a
              -> Maybe a
    goNothing _ Tip           =
      Nothing
    goNothing x (Bin _ y l r) =
      case compare x y of
        LT =>
          goJust x y l
        EQ =>
          Just y
        GT =>
          goNothing x r

||| Is the set empty? O(1)
export
null :  Set a
     -> Bool
null Tip =
  True
null _   =
  False

||| Perform a split, also returning whether the pivot
||| element was found in the original set.
||| Returns Nothing if balancing fails. O(log n)
export
splitMember :  Ord a
            => a
            -> Set a
            -> Maybe (Set a, Bool, Set a)
splitMember _ Tip =
  Just (Tip, False, Tip)
splitMember x (Bin _ y l r) =
  case compare x y of
    LT => do
      (lt, found, gt) <- splitMember x l
      gt' <- link y gt r
      Just (lt, found, gt')
    GT => do
      (lt, found, gt) <- splitMember x r
      lt' <- link y l lt
      Just (lt', found, gt)
    EQ =>
      Just (l, True, r)

||| Decompose a set into pieces based on the structure of the underlying tree.
||| This function is useful for consuming a set in parallel. O(1)
export
splitRoot :  Set a
          -> List (Set a)
splitRoot orig =
  case orig of
    Tip         =>
      []
    Bin _ v l r =>
      [l, singleton v, r]

||| Split a set into elements smaller than and greater than
||| the supplied element, excluding the element itself.
||| Returns Nothing if balancing fails. O(log n)
export
split :  Ord a
      => a
      -> Set a
      -> Maybe (Set a, Set a)
split _ Tip =
  Just (Tip, Tip)
split x (Bin _ y l r) =
  case compare x y of
    LT => do
      (lt, gt) <- split x l
      gt' <- link y gt r
      Just (lt, gt')
    GT => do
      (lt, gt) <- split x r
      lt' <- link y l lt
      Just (lt', gt)
    EQ =>
      Just (l, r)

private
isSubsetOfX :  Ord a
            => Set a
            -> Set a
            -> Maybe Bool
isSubsetOfX Tip _ =
  Just True
isSubsetOfX _ Tip =
  Just False
isSubsetOfX (Bin 1 x _ _) t =
  Just (member x t)
isSubsetOfX (Bin _ x l r) t = do
  (lt, found, gt) <- splitMember x t
  case found && size l <= size lt && size r <= size gt of
    False =>
      Just False
    True => do
      leftSubset <- isSubsetOfX l lt
      case leftSubset of
        False =>
          Just False
        True =>
          isSubsetOfX r gt

||| Indicates whether s1 is a subset of s2.
||| Returns Nothing if an internal balancing operation fails.
export
isSubsetOf :  Ord a
           => Set a
           -> Set a
           -> Maybe Bool
isSubsetOf t1 t2 =
  case size t1 <= size t2 of
    True  =>
      isSubsetOfX t1 t2
    False =>
      Just False

||| Indicates whether s1 is a proper subset of s2.
||| Returns Nothing if an internal balancing operation fails.
export
isProperSubsetOf :  Ord a
                 => Set a
                 -> Set a
                 -> Maybe Bool
isProperSubsetOf s1 s2 =
  case size s1 < size s2 of
    True  =>
      isSubsetOfX s1 s2
    False =>
      Just False

||| Check whether two sets have no elements in common.
||| Returns Nothing if an internal balancing operation fails.
export
disjoint :  Ord a
         => Set a
         -> Set a
         -> Maybe Bool
disjoint Tip _ =
  Just True
disjoint _ Tip =
  Just True
disjoint (Bin 1 x _ _) t =
  Just (notMember x t)
disjoint (Bin _ x l r) t = do
  (lt, found, gt) <- splitMember x t
  case found of
    True =>
      Just False
    False => do
      leftDisjoint <- disjoint l lt
      case leftDisjoint of
        False =>
          Just False
        True =>
          disjoint r gt

--------------------------------------------------------------------------------
--          Merge
--------------------------------------------------------------------------------

||| Merge two ordered trees.
||| All elements in the first tree must be smaller than
||| all elements in the second tree.
||| Returns Nothing if balancing fails.
private
merge :  Set a
      -> Set a
      -> Maybe (Set a)
merge Tip r =
  Just r
merge l Tip =
  Just l
merge l@(Bin sizeL x lx rx) r@(Bin sizeR y ly ry) =
  case delta * sizeL < sizeR of
    True => do
      t <- merge l ly
      balanceL y t ry
    False =>
      case delta * sizeR < sizeL of
        True => do
          t <- merge rx r
          balanceR x lx t
        False =>
          glue l r

--------------------------------------------------------------------------------
--          Filter
--------------------------------------------------------------------------------

||| Filter all elements that satisfy the predicate.
||| Returns Nothing if balancing fails.
export
filter :  Eq (Set a)
       => (a -> Bool)
       -> Set a
       -> Maybe (Set a)
filter _ Tip =
  Just Tip
filter p t@(Bin _ x l r) = do
  l' <- filter p l
  r' <- filter p r
  case p x of
    True =>
      case l == l' && r == r' of
        True  =>
          Just t
        False =>
          link x l' r'
    False =>
      merge l' r'

||| Partition a set into elements that satisfy the predicate
||| and elements that do not.
||| Returns Nothing if balancing either set fails.
partition :  Eq (Set a)
          => (a -> Bool)
          -> Set a
          -> Maybe (Set a, Set a)
partition _ Tip =
  Just (Tip, Tip)
partition p t@(Bin _ x l r) = do
  (l1, l2) <- partition p l
  (r1, r2) <- partition p r
  case p x of
    True => do
      t2 <- merge l2 r2
      case l1 == l && r1 == r of
        True =>
          Just (t, t2)
        False => do
          t1 <- link x l1 r1
          Just (t1, t2)
    False => do
      t1 <- merge l1 r1
      case l2 == l && r2 == r of
        True =>
          Just (t1, t)
        False => do
          t2 <- link x l2 r2
          Just (t1, t2)

||| Take elements while an antitone predicate holds.
||| The caller must ensure that for all elements j and k,
||| j < k implies p j >= p k.
||| Returns Nothing if balancing fails. O(log n)
export
takeWhileAntitone :  (a -> Bool)
                  -> Set a
                  -> Maybe (Set a)
takeWhileAntitone _ Tip =
  Just Tip
takeWhileAntitone p (Bin _ x l r) =
  case p x of
    True => do
      r' <- takeWhileAntitone p r
      link x l r'
    False =>
      takeWhileAntitone p l

||| Drop elements while an antitone predicate holds.
||| The caller must ensure that for all elements j and k,
||| j < k implies p j >= p k.
||| Returns Nothing if balancing fails. O(log n)
export
dropWhileAntitone :  (a -> Bool)
                  -> Set a
                  -> Maybe (Set a)
dropWhileAntitone _ Tip =
  Just Tip
dropWhileAntitone p (Bin _ x l r) =
  case p x of
    True =>
      dropWhileAntitone p r
    False => do
      l' <- dropWhileAntitone p l
      link x l' r

||| Divide a set at the point where an antitone predicate
||| stops holding.
||| The caller must ensure that for all elements j and k,
||| j < k implies p j >= p k.
||| Returns Nothing if balancing fails. O(log n)
export
spanAntitone :  (a -> Bool)
             -> Set a
             -> Maybe (Set a, Set a)
spanAntitone p0 s =
  go p0 s
  where
    go :  (a -> Bool)
       -> Set a
       -> Maybe (Set a, Set a)
    go _ Tip =
      Just (Tip, Tip)
    go p (Bin _ x l r) =
      case p x of
        True => do
          (u, v) <- go p r
          u' <- link x l u
          Just (u', v)
        False => do
          (u, v) <- go p l
          v' <- link x v r
          Just (u, v')

--------------------------------------------------------------------------------
--          Indexed
--------------------------------------------------------------------------------

||| Lookup the index of a element, which is its zero-based index in
||| the sorted sequence of elements. The index is a number from 0 up to, but not
||| including, the size of the set. O(log n)
export
lookupIndex :  Ord a
            => a
            -> Set a
            -> Maybe Nat
lookupIndex =
  go 0
  where
    go :  Nat
       -> a
       -> Set a
       -> Maybe Nat
    go _  _ Tip             =
      Nothing
    go idx x (Bin _ kx l r) =
      case compare x kx of
        LT =>
          go idx x l
        GT =>
          go (idx + size l + 1) x r
        EQ =>
          Just $ idx + size l

||| Return the zero-based index of an element in sorted order.
||| Returns Nothing if the element is not present. O(log n)
export
findIndex :  Ord a
          => a
          -> Set a
          -> Maybe Nat
findIndex =
  lookupIndex

||| Retrieve an element by its zero-based index in sorted order.
||| Returns Nothing if the index is out of range. O(log n)
export
elemAt :  Nat
       -> Set a
       -> Maybe a
elemAt _ Tip =
  Nothing
elemAt i (Bin _ x l r) =
  case compare i (size l) of
    LT =>
      elemAt i l
    GT =>
      elemAt ((i `minus` size l) `minus` 1) r
    EQ =>
      Just x

||| Delete an element at its zero-based index in sorted order.
||| Returns Nothing if the index is out of range or an
||| internal balancing operation fails. O(log n)
export
deleteAt :  Nat
         -> Set a
         -> Maybe (Set a)
deleteAt _ Tip =
  Nothing
deleteAt i (Bin _ x l r) =
  case compare i (size l) of
    LT => do
      l' <- deleteAt i l
      balanceR x l' r
    GT => do
      r' <- deleteAt ((i `minus` size l) `minus` 1) r
      balanceL x l r'
    EQ =>
      glue l r

||| Take a given number of elements in order, beginning
||| with the smallest elements.
||| Returns Nothing if balancing fails. O(log n)
export
take :  Nat
     -> Set a
     -> Maybe (Set a)
take i s =
  case i >= size s of
    True  =>
      Just s
    False =>
      go i s
  where
    go :  Nat
       -> Set a
       -> Maybe (Set a)
    go _ Tip =
      Just Tip
    go i (Bin _ x l r) =
      case i <= 0 of
        True =>
          Just Tip
        False =>
          case compare i (size l) of
            LT =>
              go i l
            GT => do
              r' <- go ((i `minus` size l) `minus` 1) r
              link x l r'
            EQ =>
              Just l

||| Drop a given number of elements in order, beginning
||| with the smallest elements.
||| Returns Nothing if balancing fails. O(log n)
export
drop :  Nat
     -> Set a
     -> Maybe (Set a)
drop i s =
  case i >= size s of
    True  =>
      Just Tip
    False =>
      go i s
  where
    go :  Nat
       -> Set a
       -> Maybe (Set a)
    go _ Tip =
      Just Tip
    go i s@(Bin _ x l r) =
      case i <= 0 of
        True =>
          Just s
        False =>
          case compare i (size l) of
            LT => do
              l' <- go i l
              link x l' r
            GT =>
              go ((i `minus` size l) `minus` 1) r
            EQ =>
              insertMin x r

||| Split a set at a particular index.
||| Returns Nothing if balancing fails. O(log n)
export
splitAt :  Nat
        -> Set a
        -> Maybe (Set a, Set a)
splitAt i s =
  case i >= size s of
    True  =>
      Just (s, Tip)
    False =>
      go i s
  where
    go :  Nat
       -> Set a
       -> Maybe (Set a, Set a)
    go _ Tip =
      Just (Tip, Tip)
    go i s@(Bin _ x l r) =
      case i <= 0 of
        True =>
          Just (Tip, s)
        False =>
          case compare i (size l) of
            LT => do
              (ll, lr) <- go i l
              r' <- link x lr r
              Just (ll, r')
            GT => do
              (rl, rr) <- go ((i `minus` size l) `minus` 1) r
              l' <- link x l rl
              Just (l', rr)
            EQ => do
              r' <- insertMin x r
              Just (l, r')

--------------------------------------------------------------------------------
--          Min/Max
--------------------------------------------------------------------------------

private
lookupMinSure :  a
              -> Set a
              -> a
lookupMinSure x Tip           =
  x
lookupMinSure _ (Bin _ x l _) =
  lookupMinSure x l

||| The minimal element of the set. Returns Nothing if the set is empty. O(log n)
export
lookupMin :  Set a
          -> Maybe a
lookupMin Tip           =
  Nothing
lookupMin (Bin _ x l _) =
  Just $ lookupMinSure x l

private
lookupMaxSure :  a
              -> Set a
              -> a
lookupMaxSure x Tip           =
  x
lookupMaxSure _ (Bin _ x _ r) =
  lookupMaxSure x r

||| The maximal element of the set. Returns Nothing if the set is empty. O(log n)
export
lookupMax :  Set a
          -> Maybe a
lookupMax Tip           =
  Nothing
lookupMax (Bin _ x _ r) =
  Just $ lookupMaxSure x r

||| Retrieve the smallest element of the set.
||| Returns Nothing if the set is empty. O(log n)
export
findMin :  Set a
        -> Maybe a
findMin =
  lookupMin

||| Retrieve the largest element of the set.
||| Returns Nothing if the set is empty. O(log n)
export
findMax :  Set a
        -> Maybe a
findMax =
  lookupMax

||| Delete the minimal element.
||| Returns Just empty if the set is empty.
||| Returns Nothing if balancing fails. O(log n)
export
deleteMin :  Set a
          -> Maybe (Set a)
deleteMin Tip =
  Just Tip
deleteMin (Bin _ _ Tip r) =
  Just r
deleteMin (Bin _ x l r) = do
  l' <- deleteMin l
  balanceR x l' r

||| Delete the maximal element.
||| Returns Just empty if the set is empty.
||| Returns Nothing if balancing fails. O(log n)
export
deleteMax :  Set a
          -> Maybe (Set a)
deleteMax Tip =
  Just Tip
deleteMax (Bin _ _ l Tip) =
  Just l
deleteMax (Bin _ x l r) = do
  r' <- deleteMax r
  balanceL x l r'

||| Retrieve the smallest element and the set stripped
||| of that element.
||| Returns Nothing if the set is empty or deletion fails.
||| O(log n)
export
minView :  Set a
        -> Maybe (a, Set a)
minView Tip =
  Nothing
minView (Bin _ x l r) =
  minViewSure x l r

||| Delete and retrieve the smallest element.
||| Returns Nothing if the set is empty or deletion fails.
||| O(log n)
export
deleteFindMin :  Set a
              -> Maybe (a, Set a)
deleteFindMin =
  minView

||| Retrieve the largest element and the set stripped
||| of that element.
||| Returns Nothing if the set is empty or deletion fails.
||| O(log n)
export
maxView :  Set a
        -> Maybe (a, Set a)
maxView Tip =
  Nothing
maxView (Bin _ x l r) =
  maxViewSure x l r

||| Delete and retrieve the largest element.
||| Returns Nothing if the set is empty or deletion fails.
||| O(log n)
export
deleteFindMax :  Set a
              -> Maybe (a, Set a)
deleteFindMax =
  maxView

--------------------------------------------------------------------------------
--          Combine
--------------------------------------------------------------------------------

||| Take the left-biased union of t1 and t2.
||| Prefers elements from t1 when duplicates are encountered.
||| Returns Nothing if balancing fails.
export
union :  Eq (Set a)
      => Eq a
      => Ord a
      => Set a
      -> Set a
      -> Maybe (Set a)
union t1 Tip =
  Just t1
union t1 (Bin 1 x _ _) =
  insertR x t1
union (Bin 1 x _ _) t2 =
  insert x t2
union Tip t2 =
  Just t2
union t1@(Bin _ x l1 r1) t2 = do
  (l2, r2) <- split x t2
  l1l2 <- union l1 l2
  r1r2 <- union r1 r2
  case l1l2 == l1 && r1r2 == r1 of
    True  =>
      Just t1
    False =>
      link x l1l2 r1r2

--------------------------------------------------------------------------------
--          Difference
--------------------------------------------------------------------------------

||| Return elements of the first set not present in the second.
||| Returns Nothing if balancing fails.
export
difference :  Ord a
           => Set a
           -> Set a
           -> Maybe (Set a)
difference Tip _ =
  Just Tip
difference t1 Tip =
  Just t1
difference t1 (Bin _ x l2 r2) = do
  (l1, r1) <- split x t1
  l1l2 <- difference l1 l2
  r1r2 <- difference r1 r2
  case size l1l2 + size r1r2 == size t1 of
    True  =>
      Just t1
    False =>
      merge l1l2 r1r2

||| Same as difference.
export
(\\) :  Ord a
     => Set a
     -> Set a
     -> Maybe (Set a)
s1 \\ s2 =
  difference s1 s2

--------------------------------------------------------------------------------
--          Intersection
--------------------------------------------------------------------------------

||| Return elements of the first set that are present
||| in both sets.
||| Returns Nothing if balancing fails.
export
intersection :  Eq (Set a)
             => Ord a
             => Set a
             -> Set a
             -> Maybe (Set a)
intersection Tip _ =
  Just Tip
intersection _ Tip =
  Just Tip
intersection t1@(Bin _ x l1 r1) t2 = do
  (l2, found, r2) <- splitMember x t2
  l1l2 <- intersection l1 l2
  r1r2 <- intersection r1 r2
  case found of
    True =>
      case l1l2 == l1 && r1r2 == r1 of
        True  =>
          Just t1
        False =>
          link x l1l2 r1r2
    False =>
      merge l1l2 r1r2

--------------------------------------------------------------------------------
--          Lists
--------------------------------------------------------------------------------

||| Convert the set to a list of elements where the elements are in descending order. O(n)
export
toDescList :  Set a
           -> List a
toDescList Tip             =
  []
toDescList t@(Bin _ _ _ _) =
  foldl (\xs, x => x :: xs) [] t

||| Convert the set to a list of elements where the elements are in ascending order. O(n)
export
toAscList :  Set a
          -> List a
toAscList Tip             =
  []
toAscList t@(Bin _ _ _ _) =
  foldr (\x, xs => x :: xs) [] t

||| Convert the set to a list of elements.
export
toList :  Set a
       -> List a
toList =
  toAscList

||| Build a set from a list of elements.
||| If the list contains identical elements, the last
||| of each identical element is retained.
||| If the elements are strictly ascending, a linear-time
||| implementation is used.
||| Returns Nothing if balancing fails. O(n * log n)
export
fromList :  Ord a
         => List a
         -> Maybe (Set a)
fromList [] =
  Just Tip
fromList (x :: []) =
  Just (Bin 1 x Tip Tip)
fromList (x0 :: xs0) =
  case notOrdered x0 xs0 of
    True  =>
      fromList' (Bin 1 x0 Tip Tip) xs0
    False =>
      go 1 (Bin 1 x0 Tip Tip) xs0
  where
    notOrdered :  a
               -> List a
               -> Bool
    notOrdered _ [] =
      False
    notOrdered x (y :: _) =
      x >= y

    fromList' :  Set a
              -> List a
              -> Maybe (Set a)
    fromList' t [] =
      Just t
    fromList' t (x :: xs) = do
      t' <- insert x t
      fromList' t' xs

    create :  Nat
           -> List a
           -> Maybe (Set a, List a, List a)
    create _ [] =
      Just (Tip, [], [])
    create s xs@(x :: xss) =
      case s == 1 of
        True =>
          case notOrdered x xss of
            True  =>
              Just (Bin 1 x Tip Tip, [], xss)
            False =>
              Just (Bin 1 x Tip Tip, xss, [])
        False => do
          res <- assert_total $
            create (integerToNat (natToInteger s `shiftR` 1)) xs
          case res of
            (_, [], _) =>
              Just res
            (l, [y], zs) => do
              l' <- insertMax y l
              Just (l', [], zs)
            (l, ys@(y :: yss), _) =>
              case notOrdered y yss of
                True =>
                  Just (l, [], ys)
                False => do
                  (r, zs, ws) <- assert_total $
                    create
                      (integerToNat (natToInteger s `shiftR` 1))
                      yss
                  t <- link y l r
                  Just (t, zs, ws)

    go :  Nat
       -> Set a
       -> List a
       -> Maybe (Set a)
    go _ t [] =
      Just t
    go _ t (x :: []) =
      insertMax x t
    go s l xs@(x :: xss) =
      case notOrdered x xss of
        True =>
          fromList' l xs
        False => do
          res <- assert_total $ create s xss
          case res of
            (r, ys, []) => do
              t <- link x l r
              assert_total $
                go
                  (integerToNat (natToInteger s `shiftL` 1))
                  t
                  ys
            (r, _, ys) => do
              t <- link x l r
              fromList' t ys

--------------------------------------------------------------------------------
--          Map
--------------------------------------------------------------------------------

||| Map a strictly increasing function over all elements in
||| the set. O(n)
|||
||| The caller must ensure that for all elements x and y,
||| x < y implies f x < f y.
export
mapMonotonic :  (a -> b)
             -> Set a
             -> Set b
mapMonotonic _ Tip =
  Tip
mapMonotonic f (Bin sz x l r) =
  Bin sz (f x)
    (mapMonotonic f l)
    (mapMonotonic f r)

||| Map a function over all elements in the set.
||| The resulting set preserves ordering and uniqueness.
||| O(n * log(n))
export
map :  Ord b
    => (a -> b)
    -> Set a
    -> Maybe (Set b)
map f s =
  fromList (Prelude.map f (toList s))

--------------------------------------------------------------------------------
--          Disjoint Union
--------------------------------------------------------------------------------

||| Calculate the disjoint union of two sets. O(n + m)
export
disjointUnion :  Set a
              -> Set b
              -> Maybe (Set (Either a b))
disjointUnion as bs =
  merge (mapMonotonic Left as)
        (mapMonotonic Right bs)

--------------------------------------------------------------------------------
--          Interfaces
--------------------------------------------------------------------------------

export
Show (List a) => Show (Set a) where
  show s = "fromList " ++ (show $ toList s)
