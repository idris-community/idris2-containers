||| Finite Maps
module Data.Map

import public Data.Map.Internal

import Data.Bits
import Data.List

%hide Prelude.null
%hide Prelude.toList

%default total

--------------------------------------------------------------------------------
--          Creating Maps
--------------------------------------------------------------------------------

||| The empty map. O(1)
export
empty : Map k v
empty = Tip

--------------------------------------------------------------------------------
--          Folds
--------------------------------------------------------------------------------

||| Fold the values in the map using the given left-associative binary operator. O(n)
export
foldl :  (v -> w -> v)
      -> v
      -> Map k w
      -> v
foldl f z Tip             =
  z
foldl f z (Bin _ _ x l r) =
  foldl f (f (foldl f z l) x) r

||| Fold the values in the map using the given right-associative binary operator. O(n)
export
foldr :  (v -> w -> w)
      -> w
      -> Map k v
      -> w
foldr f z Tip             =
  z
foldr f z (Bin _ _ x l r) =
  foldr f (f x (foldr f z r)) l

||| Fold the keys and values in the map using the given left-associative binary operator. O(n)
export
foldlWithKey :  (v -> k -> w -> v)
             -> v
             -> Map k w
             -> v
foldlWithKey f z Tip              =
  z
foldlWithKey f z (Bin _ kx x l r) =
  foldlWithKey f (f (foldlWithKey f z l) kx x) r

||| Fold the keys and values in the map using the given right-associative binary operator. O(n)
export
foldrWithKey :  (k -> v -> w -> w)
             -> w
             -> Map k v
             -> w
foldrWithKey f z Tip              =
  z
foldrWithKey f z (Bin _ kx x l r) =
  foldrWithKey f (f kx x (foldrWithKey f z r)) l

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

||| Insert a new key and value in the map.
||| If the key is already present in the map, the associated value is
||| replaced with the supplied value.
||| Returns Nothing if balancing fails.
export
insert :  Eq (Map k v)
       => Eq v
       => Ord k
       => k
       -> v
       -> Map k v
       -> Maybe (Map k v)
insert kx0 vx0 m =
  go kx0 kx0 vx0 m
  where
    go :  k
       -> k
       -> v
       -> Map k v
       -> Maybe (Map k v)
    go orig _ x Tip =
      Just (singleton orig x)
    go orig kx x t@(Bin sz ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go orig kx x l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceL ky y l' r
        GT => do
          r' <- go orig kx x r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceR ky y l r'
        EQ =>
          case x == y && orig == ky of
            True  =>
              Just t
            False =>
              Just (Bin sz orig x l r)

private
insertR :  Eq (Map k v)
        => Eq v
        => Ord k
        => k
        -> v
        -> Map k v
        -> Maybe (Map k v)
insertR kx0 =
  go kx0 kx0
  where
    go :  k
       -> k
       -> v
       -> Map k v
       -> Maybe (Map k v)
    go orig _ x Tip =
      Just (singleton orig x)
    go orig kx x t@(Bin _ ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go orig kx x l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceL ky y l' r
        GT => do
          r' <- go orig kx x r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceR ky y l r'
        EQ =>
          Just t

||| Insert with a function combining the new and old values.
||| Returns Nothing if balancing fails. O(log n)
export
insertWith :  Ord k
           => (v -> v -> v)
           -> k
           -> v
           -> Map k v
           -> Maybe (Map k v)
insertWith =
  go
  where
    go :  (a -> a -> a)
       -> k
       -> a
       -> Map k a
       -> Maybe (Map k a)
    go _ kx x Tip =
      Just (singleton kx x)
    go f kx x (Bin sy ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go f kx x l
          balanceL ky y l' r
        GT => do
          r' <- go f kx x r
          balanceR ky y l r'
        EQ =>
          Just (Bin sy kx (f x y) l r)

private
insertWithR :  Ord k
            => (v -> v -> v)
            -> k
            -> v
            -> Map k v
            -> Maybe (Map k v)
insertWithR =
  go
  where
    go :  (v -> v -> v)
       -> k
       -> v
       -> Map k v
       -> Maybe (Map k v)
    go _ kx x Tip =
      Just (singleton kx x)
    go f kx x (Bin sy ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go f kx x l
          balanceL ky y l' r
        GT => do
          r' <- go f kx x r
          balanceR ky y l r'
        EQ =>
          Just (Bin sy ky (f y x) l r)

private
insertWithKeyR :  Ord k
               => (k -> v -> v -> v)
               -> k
               -> v
               -> Map k v
               -> Maybe (Map k v)
insertWithKeyR =
  go
  where
    go :  (k -> v -> v -> v)
       -> k
       -> v
       -> Map k v
       -> Maybe (Map k v)
    go _ kx x Tip =
      Just (singleton kx x)
    go f kx x (Bin sy ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go f kx x l
          balanceL ky y l' r
        GT => do
          r' <- go f kx x r
          balanceR ky y l r'
        EQ =>
          Just (Bin sy ky (f ky y x) l r)

||| Insert with a function combining the key, new value
||| and old value.
||| Returns Nothing if balancing fails. O(log n)
export
insertWithKey :  Ord k
              => (k -> v -> v -> v)
              -> k
              -> v
              -> Map k v
              -> Maybe (Map k v)
insertWithKey =
  go
  where
    go :  (k -> v -> v -> v)
       -> k
       -> v
       -> Map k v
       -> Maybe (Map k v)
    go _ kx x Tip =
      Just (singleton kx x)
    go f kx x (Bin sy ky y l r) =
      case compare kx ky of
        LT => do
          l' <- go f kx x l
          balanceL ky y l' r
        GT => do
          r' <- go f kx x r
          balanceR ky y l r'
        EQ =>
          Just (Bin sy kx (f kx x y) l r)

||| Combines insertion with retrieval of the old value.
|||
||| Outer Nothing means an internal balancing operation failed.
||| Inner Nothing means the key was not previously present.
||| Inner Just contains the previous value.
||| O(log n)
export
insertLookupWithKey :  Ord k
                    => (k -> v -> v -> v)
                    -> k
                    -> v
                    -> Map k v
                    -> Maybe (Maybe v, Map k v)
insertLookupWithKey f0 k0 x0 =
  go f0 k0 x0
  where
    go :  (k -> a -> a -> a)
       -> k
       -> a
       -> Map k a
       -> Maybe (Maybe a, Map k a)
    go _ kx x Tip =
      Just (Nothing, singleton kx x)
    go f kx x (Bin sy ky y l r) =
      case compare kx ky of
        LT => do
          (found, l') <- go f kx x l
          t' <- balanceL ky y l' r
          Just (found, t')
        GT => do
          (found, r') <- go f kx x r
          t' <- balanceR ky y l r'
          Just (found, t')
        EQ =>
          Just (Just y, Bin sy kx (f kx x y) l r)

--------------------------------------------------------------------------------
--          Deletion/Update
--------------------------------------------------------------------------------

||| Delete a key and its value from the map.
||| When the key is not a member of the map, the original
||| map is returned.
||| Returns Nothing if balancing fails.
export
delete :  Eq (Map k v)
       => Eq k
       => Ord k
       => k
       -> Map k v
       -> Maybe (Map k v)
delete =
  go
  where
    go :  k
       -> Map k v
       -> Maybe (Map k v)
    go _ Tip =
      Just Tip
    go k t@(Bin _ kx x l r) =
      case compare k kx of
        LT => do
          l' <- go k l
          case l' == l of
            True  =>
              Just t
            False =>
              balanceR kx x l' r
        GT => do
          r' <- go k r
          case r' == r of
            True  =>
              Just t
            False =>
              balanceL kx x l r'
        EQ =>
          glue l r

||| Adjust a value at a specific key. When the key is not
||| a member of the map, the original map is returned. O(log n)
export
adjustWithKey :  Ord k
              => (k -> v -> v)
              -> k
              -> Map k v
              -> Map k v
adjustWithKey =
  go
  where
    go :  (k -> v -> v)
       -> k
       -> Map k v
       -> Map k v
    go _ _ Tip               =
      Tip
    go f k (Bin sx kx x l r) =
      case compare k kx of
        LT =>
          Bin sx kx x (go f k l) r
        GT =>
          Bin sx kx x l (go f k r)
        EQ =>
          Bin sx kx (f kx x) l r

||| Update a value at a specific key with the result of the provided function.
||| When the key is not a member of the map, the original map is returned. O(log n)
export
adjust :  Ord k
       => (v -> v)
       -> k
       -> Map k v
       -> Map k v
adjust f =
  adjustWithKey (\_, x => f x)

||| Update the value associated with a key.
||| If the supplied function returns Nothing, the binding
||| is deleted.
||| Returns Nothing if balancing fails. O(log n)
export
updateWithKey :  Ord k
              => (k -> v -> Maybe v)
              -> k
              -> Map k v
              -> Maybe (Map k v)
updateWithKey =
  go
  where
    go :  (k -> v -> Maybe v)
       -> k
       -> Map k v
       -> Maybe (Map k v)
    go _ _ Tip =
      Just Tip
    go f k (Bin sx kx x l r) =
      case compare k kx of
        LT => do
          l' <- go f k l
          balanceR kx x l' r
        GT => do
          r' <- go f k r
          balanceL kx x l r'
        EQ =>
          case f kx x of
            Just x' =>
              Just (Bin sx kx x' l r)
            Nothing =>
              glue l r

||| Update the value associated with a key.
||| If the supplied function returns Nothing, the binding
||| is deleted.
||| Returns Nothing if balancing fails. O(log n)
export
update :  Ord k
       => (v -> Maybe v)
       -> k
       -> Map k v
       -> Maybe (Map k v)
update f =
  updateWithKey (\_, x => f x)

||| Lookup and update a binding.
||| Returns the updated value if the binding is updated,
||| or the original value if the binding is deleted.
|||
||| Outer Nothing means an internal operation failed.
||| Inner Nothing means the key was absent.
||| O(log n)
export
updateLookupWithKey :  Ord k
                    => (k -> v -> Maybe v)
                    -> k
                    -> Map k v
                    -> Maybe (Maybe v, Map k v)
updateLookupWithKey f0 k0 =
  go f0 k0
  where
    go :  (k -> v -> Maybe v)
       -> k
       -> Map k v
       -> Maybe (Maybe v, Map k v)
    go _ _ Tip =
      Just (Nothing, Tip)
    go f k (Bin sx kx x l r) =
      case compare k kx of
        LT => do
          (found, l') <- go f k l
          t' <- balanceR kx x l' r
          Just (found, t')
        GT => do
          (found, r') <- go f k r
          t' <- balanceL kx x l r'
          Just (found, t')
        EQ =>
          case f kx x of
            Just x' =>
              Just (Just x', Bin sx kx x' l r)
            Nothing => do
              t' <- glue l r
              Just (Just x, t')

||| Alter the value associated with a key, or its absence.
||| Can be used to insert, delete or update a binding.
||| Returns Nothing if balancing fails. O(log n)
export
alter :  Ord k
      => (Maybe v -> Maybe v)
      -> k
      -> Map k v
      -> Maybe (Map k v)
alter =
  go
  where
    go :  (Maybe v -> Maybe v)
       -> k
       -> Map k v
       -> Maybe (Map k v)
    go f k Tip =
      case f Nothing of
        Nothing =>
          Just Tip
        Just x =>
          Just (singleton k x)
    go f k (Bin sx kx x l r) =
      case compare k kx of
        LT => do
          l' <- go f k l
          balance kx x l' r
        GT => do
          r' <- go f k r
          balance kx x l r'
        EQ =>
          case f (Just x) of
            Just x' =>
              Just (Bin sx kx x' l r)
            Nothing =>
              glue l r

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Lookup the value at a key in the map.
||| The function will return the corresponding value as (Just value),
||| or Nothing if the key isn't in the map. O(log n)
export
lookup :  Ord k
       => k
       -> Map k v
       -> Maybe v
lookup =
  go
  where
    go :  k
       -> Map k v
       -> Maybe v
    go _ Tip              =
      Nothing
    go k (Bin _ kx x l r) =
      case compare k kx of
        LT =>
          go k l
        GT =>
          go k r
        EQ =>
          Just x

||| Find the value at a key.
||| Returns Nothing when the element can not be found. O(log n)
export
(!?) :  Ord k
     => Map k v
     -> k
     -> Maybe v
(!?) m k =
  lookup k m

||| Is the key a member of the map? See also notMember. O(log n)
export
member :  Ord k
       => k
       -> Map k v
       -> Bool
member _ Tip              =
  False
member k (Bin _ kx _ l r) =
  case compare k kx of
    LT =>
      member k l
    GT =>
      member k r
    EQ =>
      True

||| Is the key not a member of the map? See also member. O(log n)
export
notMember :  Ord k
          => k
          -> Map k v
          -> Bool
notMember k m =
  not $
    member k m

||| Find the value associated with a key.
||| Returns Nothing if the key is not present. O(log n)
export
find :  Ord k
     => k
     -> Map k v
     -> Maybe v
find = lookup

||| Find the value associated with a key.
||| Returns Nothing if the key is not present. O(log n)
export
(!!) :  Ord k
     => Map k v
     -> k
     -> Maybe v
(!!) m k =
  find k m

||| The expression (findWithDefault def k map) returns
||| the value at key k or returns default value def
||| when the key is not in the map. O(log n)
export
findWithDefault :  Ord k
                => v
                -> k
                -> Map k v
                -> v
findWithDefault def _ Tip              =
  def
findWithDefault def k (Bin _ kx x l r) =
  case compare k kx of
    LT =>
      findWithDefault def k l
    GT =>
      findWithDefault def k r
    EQ =>
      x

||| Find largest key smaller than the given one and return the
||| corresponding (key, value) pair. O(log n)
export
lookupLT :  Ord k
         => k
         -> Map k v
         -> Maybe (k, v)
lookupLT =
  goNothing
  where
    goJust :  k
           -> k
           -> v
           -> Map k v
           -> Maybe (k, v)
    goJust _ kx' x' Tip              =
      Just (kx', x')
    goJust k kx' x' (Bin _ kx x l r) =
      case k <= kx of
        True  =>
          goJust k kx' x' l
        False =>
          goJust k kx x r
    goNothing :  k
              -> Map k v
              -> Maybe (k, v)
    goNothing _ Tip              =
      Nothing
    goNothing k (Bin _ kx x l r) =
      case k <= kx of
        True  =>
          goNothing k l
        False =>
          goJust k kx x r

||| Find smallest key greater than the given one and return the
||| corresponding (key, value) pair. O(log n)
export
lookupGT :  Ord k
         => k
         -> Map k v
         -> Maybe (k, v)
lookupGT =
  goNothing
  where
    goJust :  k
           -> k
           -> v
           -> Map k v
           -> Maybe (k, v)
    goJust _ kx' x' Tip              =
      Just (kx',x')
    goJust k kx' x' (Bin _ kx x l r) =
      case k < kx of
        True  =>
          goJust k kx x l
        False =>
          goJust k kx' x' r
    goNothing :  k
              -> Map k v
              -> Maybe (k, v)
    goNothing _ Tip              =
      Nothing
    goNothing k (Bin _ kx x l r) =
      case k < kx of
        True  =>
          goJust k kx x l
        False =>
          goNothing k r

||| Find largest key smaller or equal to the given one and return
||| the corresponding (key, value) pair. O(log n)
export
lookupLE :  Ord k
         => k
         -> Map k v
         -> Maybe (k, v)
lookupLE =
  goNothing
  where
    goJust :  k
           -> k
           -> v
           -> Map k v
           -> Maybe (k, v)
    goJust _ kx' x' Tip              =
      Just (kx', x')
    goJust k kx' x' (Bin _ kx x l r) =
      case compare k kx of
        LT =>
          goJust k kx' x' l
        EQ =>
          Just (kx,x)
        GT =>
          goJust k kx x r
    goNothing :  k
              -> Map k v
              -> Maybe (k, v)
    goNothing _ Tip              =
      Nothing
    goNothing k (Bin _ kx x l r) =
      case compare k kx of
        LT =>
          goNothing k l
        EQ =>
          Just (kx,x)
        GT =>
          goJust k kx x r

||| Find smallest key greater or equal to the given one and return
||| the corresponding (key, value) pair. O(log n)
export
lookupGE :  Ord k
         => k
         -> Map k v
         -> Maybe (k, v)
lookupGE =
  goNothing
  where
    goJust :  k
           -> k
           -> v
           -> Map k v
           -> Maybe (k, v)
    goJust _ kx' x' Tip              =
      Just (kx', x')
    goJust k kx' x' (Bin _ kx x l r) =
      case compare k kx of
        LT =>
          goJust k kx x l
        EQ =>
          Just (kx, x)
        GT =>
          goJust k kx' x' r
    goNothing :  k
              -> Map k v
              -> Maybe (k, v)
    goNothing _ Tip              =
      Nothing
    goNothing k (Bin _ kx x l r) =
      case compare k kx of
        LT =>
          goJust k kx x l
        EQ =>
          Just (kx, x)
        GT =>
          goNothing k r

--------------------------------------------------------------------------------
--          Size
--------------------------------------------------------------------------------

||| Is the map empty? O(1)
export
null :  Map k v
     -> Bool
null Tip =
  True
null _   =
  False

--------------------------------------------------------------------------------
--          Filter
--------------------------------------------------------------------------------

private
splitMember :  Ord k
            => k
            -> Map k v
            -> Maybe (Map k v, Bool, Map k v)
splitMember k0 m =
  go k0 m
  where
    go :  k
       -> Map k v
       -> Maybe (Map k v, Bool, Map k v)
    go k Tip =
      Just (Tip, False, Tip)
    go k (Bin _ kx x l r) =
      case compare k kx of
        LT => do
          (lt, z, gt) <- go k l
          gt' <- link kx x gt r
          Just (lt, z, gt')
        GT => do
          (lt, z, gt) <- go k r
          lt' <- link kx x l lt
          Just (lt', z, gt)
        EQ =>
          Just (l, True, r)

||| Decompose a map into pieces based on the structure of the underlying tree.
||| This function is useful for consuming a map in parallel. O(1)
export
splitRoot :  Map k v
          -> List (Map k v)
splitRoot orig =
  case orig of
    Tip           =>
      []
    Bin _ k v l r =>
      [l, singleton k v, r]

||| Split a map around the supplied key, also returning
||| the associated value if the key exists.
||| Returns Nothing if balancing fails. O(log n)
export
splitLookup :  Ord k
            => k
            -> Map k v
            -> Maybe (Map k v, Maybe v, Map k v)
splitLookup k0 m =
  go k0 m
  where
    go :  k
       -> Map k v
       -> Maybe (Map k v, Maybe v, Map k v)
    go k Tip =
      Just (Tip, Nothing, Tip)
    go k (Bin _ kx x l r) =
      case compare k kx of
        LT => do
          (lt, z, gt) <- go k l
          gt' <- link kx x gt r
          Just (lt, z, gt')
        GT => do
          (lt, z, gt) <- go k r
          lt' <- link kx x l lt
          Just (lt', z, gt)
        EQ =>
          Just (l, Just x, r)

||| Split a map into bindings with keys smaller than and
||| greater than the supplied key, excluding the key itself.
||| Returns Nothing if balancing fails. O(log n)
export
split :  Ord k
      => k
      -> Map k v
      -> Maybe (Map k v, Map k v)
split k0 m =
  go k0 m
  where
    go :  k
       -> Map k v
       -> Maybe (Map k v, Map k v)
    go k Tip =
      Just (Tip, Tip)
    go k (Bin _ kx x l r) =
      case compare k kx of
        LT => do
          (lt, gt) <- go k l
          gt' <- link kx x gt r
          Just (lt, gt')
        GT => do
          (lt, gt) <- go k r
          lt' <- link kx x l lt
          Just (lt', gt)
        EQ =>
          Just (l, r)

||| Filter bindings satisfying the supplied predicate.
||| Returns Nothing if balancing fails.
export
filterWithKey :  Eq (Map k v)
              => (k -> v -> Bool)
              -> Map k v
              -> Maybe (Map k v)
filterWithKey _ Tip =
  Just Tip
filterWithKey p t@(Bin _ kx x l r) = do
  l' <- filterWithKey p l
  r' <- filterWithKey p r
  case p kx x of
    True =>
      case l' == l && r' == r of
        True  =>
          Just t
        False =>
          link kx x l' r'
    False =>
      link2 l' r'

||| Filter bindings whose values satisfy the predicate.
||| Returns Nothing if balancing fails.
export
filter :  Eq (Map k v)
       => (v -> Bool)
       -> Map k v
       -> Maybe (Map k v)
filter p =
  filterWithKey (\_, x => p x)

||| Partition a map into bindings satisfying the predicate
||| and bindings not satisfying the predicate.
||| Returns Nothing if balancing either map fails.
export
partitionWithKey :  Eq (Map k v)
                 => (k -> v -> Bool)
                 -> Map k v
                 -> Maybe (Map k v, Map k v)
partitionWithKey =
  go
  where
    go :  (k -> v -> Bool)
       -> Map k v
       -> Maybe (Map k v, Map k v)
    go _ Tip =
      Just (Tip, Tip)
    go p t@(Bin _ kx x l r) = do
      (l1, l2) <- go p l
      (r1, r2) <- go p r
      case p kx x of
        True => do
          t2 <- link2 l2 r2
          case l1 == l && r1 == r of
            True =>
              Just (t, t2)
            False => do
              t1 <- link kx x l1 r1
              Just (t1, t2)
        False => do
          t1 <- link2 l1 r1
          case l2 == l && r2 == r of
            True =>
              Just (t1, t)
            False => do
              t2 <- link kx x l2 r2
              Just (t1, t2)

||| Partition a map according to a predicate on its values.
||| Returns Nothing if balancing either map fails.
export
partition :  Eq (Map k v)
          => (v -> Bool)
          -> Map k v
          -> Maybe (Map k v, Map k v)
partition p =
  partitionWithKey (\_, x => p x)

||| Take bindings while an antitone predicate on the keys holds.
||| Returns Nothing if balancing fails. O(log n)
export
takeWhileAntitone :  (k -> Bool)
                  -> Map k v
                  -> Maybe (Map k v)
takeWhileAntitone _ Tip =
  Just Tip
takeWhileAntitone p (Bin _ kx x l r) =
  case p kx of
    True => do
      r' <- takeWhileAntitone p r
      link kx x l r'
    False =>
      takeWhileAntitone p l

||| Drop bindings while an antitone predicate on the keys holds.
||| Returns Nothing if balancing fails. O(log n)
export
dropWhileAntitone :  (k -> Bool)
                  -> Map k v
                  -> Maybe (Map k v)
dropWhileAntitone _ Tip =
  Just Tip
dropWhileAntitone p (Bin _ kx x l r) =
  case p kx of
    True =>
      dropWhileAntitone p r
    False => do
      l' <- dropWhileAntitone p l
      link kx x l' r

||| Split a map at the point where an antitone predicate
||| on its keys stops holding.
||| Returns Nothing if balancing fails. O(log n)
export
spanAntitone :  (k -> Bool)
             -> Map k v
             -> Maybe (Map k v, Map k v)
spanAntitone p0 m =
  go p0 m
  where
    go :  (k -> Bool)
       -> Map k v
       -> Maybe (Map k v, Map k v)
    go _ Tip =
      Just (Tip, Tip)
    go p (Bin _ kx x l r) =
      case p kx of
        True => do
          (u, v) <- go p r
          u' <- link kx x l u
          Just (u', v)
        False => do
          (u, v) <- go p l
          v' <- link kx x v r
          Just (u, v')

||| Transform values, removing bindings for which the supplied
||| function returns Nothing.
||| Returns Nothing if balancing fails.
export
mapMaybeWithKey :  (k -> a -> Maybe b)
                -> Map k a
                -> Maybe (Map k b)
mapMaybeWithKey _ Tip =
  Just Tip
mapMaybeWithKey f (Bin _ kx x l r) = do
  l' <- mapMaybeWithKey f l
  r' <- mapMaybeWithKey f r
  case f kx x of
    Just y =>
      link kx y l' r'
    Nothing =>
      link2 l' r'

||| Transform values, removing bindings for which the supplied
||| function returns Nothing.
||| Returns Nothing if balancing fails.
export
mapMaybe :  (a -> Maybe b)
         -> Map k a
         -> Maybe (Map k b)
mapMaybe f =
  mapMaybeWithKey (\_, x => f x)

||| Transform and partition bindings according to the Left
||| and Right results of the supplied function.
||| Returns Nothing if balancing either map fails.
export
mapEitherWithKey :  (k -> a -> Either b c)
                -> Map k a
                -> Maybe (Map k b, Map k c)
mapEitherWithKey =
  go
  where
    go :  (k -> a -> Either b c)
       -> Map k a
       -> Maybe (Map k b, Map k c)
    go _ Tip =
      Just (Tip, Tip)
    go f (Bin _ kx x l r) = do
      (l1, l2) <- go f l
      (r1, r2) <- go f r
      case f kx x of
        Left y => do
          t1 <- link kx y l1 r1
          t2 <- link2 l2 r2
          Just (t1, t2)
        Right z => do
          t1 <- link2 l1 r1
          t2 <- link kx z l2 r2
          Just (t1, t2)

||| Map values and separate the Left and Right results.
||| Returns Nothing if balancing either map fails.
export
mapEither :  (a -> Either b c)
          -> Map k a
          -> Maybe (Map k b, Map k c)
mapEither f =
  mapEitherWithKey (\_, x => f x)

--------------------------------------------------------------------------------
--          Submap
--------------------------------------------------------------------------------

private
submap' :  Ord a
        => (b -> c -> Bool)
        -> Map a b
        -> Map a c
        -> Maybe Bool
submap' _ Tip _ =
  Just True
submap' _ _ Tip =
  Just False
submap' f (Bin 1 kx x _ _) t =
  case lookup kx t of
    Just y  =>
      Just (f x y)
    Nothing =>
      Just False
submap' f (Bin _ kx x l r) t = do
  (lt, found, gt) <- splitLookup kx t
  case found of
    Nothing =>
      Just False
    Just y =>
      case f x y && size l <= size lt && size r <= size gt of
        False =>
          Just False
        True => do
          leftSubset <- submap' f l lt
          case leftSubset of
            False =>
              Just False
            True =>
              submap' f r gt

||| Check whether every binding in the first map has a
||| corresponding binding in the second map satisfying
||| the supplied predicate.
||| Returns Nothing if an internal operation fails.
export
isSubmapOfBy :  Ord k
             => (a -> b -> Bool)
             -> Map k a
             -> Map k b
             -> Maybe Bool
isSubmapOfBy f t1 t2 =
  case size t1 <= size t2 of
    True  =>
      submap' f t1 t2
    False =>
      Just False

||| Check whether the first map is a submap of the second.
||| Returns Nothing if an internal operation fails.
export
isSubmapOf :  Eq v
           => Ord k
           => Map k v
           -> Map k v
           -> Maybe Bool
isSubmapOf m1 m2 =
  isSubmapOfBy (==) m1 m2

||| Check whether the first map is a proper submap of the
||| second according to the supplied predicate.
||| Returns Nothing if an internal operation fails.
export
isProperSubmapOfBy :  Ord k
                   => (a -> b -> Bool)
                   -> Map k a
                   -> Map k b
                   -> Maybe Bool
isProperSubmapOfBy f t1 t2 =
  case size t1 < size t2 of
    True  =>
      submap' f t1 t2
    False =>
      Just False

||| Check whether the first map is a proper submap of the second.
||| Returns Nothing if an internal operation fails.
export
isProperSubmapOf :  Eq v
                 => Ord k
                 => Map k v
                 -> Map k v
                 -> Maybe Bool
isProperSubmapOf m1 m2 =
  isProperSubmapOfBy (==) m1 m2

--------------------------------------------------------------------------------
--          Indexed
--------------------------------------------------------------------------------

||| Lookup the index of a key, which is its zero-based index in
||| the sequence sorted by keys. The index is a number from 0 up to, but not
||| including, the size of the map. O(log n)
export
lookupIndex :  Ord k
            => k
            -> Map k v
            -> Maybe Nat
lookupIndex =
  go 0
  where
    go :  Nat
       -> k
       -> Map k a
       -> Maybe Nat
    go _  _ Tip               =
      Nothing
    go idx k (Bin _ kx _ l r) =
      case compare k kx of
        LT =>
          go idx k l
        GT =>
          go (idx + size l + 1) k r
        EQ =>
          Just $ idx + size l

||| Return the zero-based index of a key in key order.
||| Returns Nothing if the key is not present. O(log n)
export
findIndex :  Ord k
          => k
          -> Map k v
          -> Maybe Nat
findIndex =
  lookupIndex

||| Retrieve an element by its zero-based index in key order.
||| Returns Nothing if the index is out of range. O(log n)
export
elemAt :  Nat
       -> Map k v
       -> Maybe (k, v)
elemAt _ Tip =
  Nothing
elemAt i (Bin _ kx x l r) =
  case compare i (size l) of
    LT =>
      elemAt i l
    GT =>
      elemAt ((i `minus` size l) `minus` 1) r
    EQ =>
      Just (kx, x)

||| Update an element at its zero-based index in key order.
||| If the supplied function returns Nothing, the element
||| is deleted.
||| Returns Nothing if the index is out of range or an
||| internal balancing operation fails. O(log n)
export
updateAt :  (k -> v -> Maybe v)
         -> Nat
         -> Map k v
         -> Maybe (Map k v)
updateAt _ _ Tip =
  Nothing
updateAt f i (Bin sx kx x l r) =
  case compare i (size l) of
    LT => do
      l' <- updateAt f i l
      balanceR kx x l' r
    GT => do
      r' <- updateAt f ((i `minus` size l) `minus` 1) r
      balanceL kx x l r'
    EQ =>
      case f kx x of
        Just x' =>
          Just (Bin sx kx x' l r)
        Nothing =>
          glue l r

||| Delete an element at its zero-based index in key order.
||| Returns Nothing if the index is out of range or an
||| internal balancing operation fails. O(log n)
export
deleteAt :  Nat
         -> Map k v
         -> Maybe (Map k v)
deleteAt =
  updateAt (\_, _ => Nothing)

||| Take the first n bindings in ascending key order.
||| Returns Nothing if balancing fails. O(log n)
export
take :  Nat
     -> Map k v
     -> Maybe (Map k v)
take i m =
  case i >= size m of
    True  =>
      Just m
    False =>
      go i m
  where
    go :  Nat
       -> Map k v
       -> Maybe (Map k v)
    go _ Tip =
      Just Tip
    go i (Bin _ kx x l r) =
      case i <= 0 of
        True =>
          Just Tip
        False =>
          case compare i (size l) of
            LT =>
              go i l
            GT => do
              r' <- go ((i `minus` size l) `minus` 1) r
              link kx x l r'
            EQ =>
              Just l

||| Drop the first n bindings in ascending key order.
||| Returns Nothing if balancing fails. O(log n)
export
drop :  Nat
     -> Map k v
     -> Maybe (Map k v)
drop i m =
  case i >= size m of
    True  =>
      Just Tip
    False =>
      go i m
  where
    go :  Nat
       -> Map k v
       -> Maybe (Map k v)
    go _ Tip =
      Just Tip
    go i m@(Bin _ kx x l r) =
      case i <= 0 of
        True =>
          Just m
        False =>
          case compare i (size l) of
            LT => do
              l' <- go i l
              link kx x l' r
            GT =>
              go ((i `minus` size l) `minus` 1) r
            EQ =>
              insertMin kx x r

||| Split a map at a particular index in ascending key order.
||| Returns Nothing if balancing fails. O(log n)
export
splitAt :  Nat
        -> Map k v
        -> Maybe (Map k v, Map k v)
splitAt i m =
  case i >= size m of
    True  =>
      Just (m, Tip)
    False =>
      go i m
  where
    go :  Nat
       -> Map k v
       -> Maybe (Map k v, Map k v)
    go _ Tip =
      Just (Tip, Tip)
    go i m@(Bin _ kx x l r) =
      case i <= 0 of
        True =>
          Just (Tip, m)
        False =>
          case compare i (size l) of
            LT => do
              (ll, lr) <- go i l
              r' <- link kx x lr r
              Just (ll, r')
            GT => do
              (rl, rr) <- go ((i `minus` size l) `minus` 1) r
              l' <- link kx x l rl
              Just (l', rr)
            EQ => do
              r' <- insertMin kx x r
              Just (l, r')

--------------------------------------------------------------------------------
--          Min/Max
--------------------------------------------------------------------------------

private
lookupMinSure :  k
              -> v
              -> Map k v
              -> (k, v)
lookupMinSure k v Tip             =
  (k, v)
lookupMinSure _ _ (Bin _ k v l _) =
  lookupMinSure k v l

||| The minimal key of the map. Returns Nothing if the map is empty. O(log n)
export
lookupMin :  Map k v
          -> Maybe (k, v)
lookupMin Tip             =
  Nothing
lookupMin (Bin _ k v l _) =
  Just $ lookupMinSure k v l

private
lookupMaxSure :  k
              -> v
              -> Map k v
              -> (k, v)
lookupMaxSure k v Tip             =
  (k, v)
lookupMaxSure _ _ (Bin _ k v _ r) =
  lookupMaxSure k v r

||| The maximal key of the map. Returns Nothing if the map is empty. O(log n)
export
lookupMax :  Map k v
          -> Maybe (k, v)
lookupMax Tip             =
  Nothing
lookupMax (Bin _ k v _ r) =
  Just $ lookupMaxSure k v r

||| Retrieve the binding with the smallest key.
||| Returns Nothing if the map is empty. O(log n)
export
findMin :  Map k v
        -> Maybe (k, v)
findMin =
  lookupMin

||| Retrieve the binding with the largest key.
||| Returns Nothing if the map is empty. O(log n)
export
findMax :  Map k v
        -> Maybe (k, v)
findMax =
  lookupMax

||| Delete the binding with the smallest key.
||| Returns Just empty if the map is empty.
||| Returns Nothing if balancing fails. O(log n)
export
deleteMin :  Map k v
          -> Maybe (Map k v)
deleteMin Tip =
  Just Tip
deleteMin (Bin _ _ _ Tip r) =
  Just r
deleteMin (Bin _ kx x l r) = do
  l' <- deleteMin l
  balanceR kx x l' r

||| Delete the binding with the largest key.
||| Returns Just empty if the map is empty.
||| Returns Nothing if balancing fails. O(log n)
export
deleteMax :  Map k v
          -> Maybe (Map k v)
deleteMax Tip =
  Just Tip
deleteMax (Bin _ _ _ l Tip) =
  Just l
deleteMax (Bin _ kx x l r) = do
  r' <- deleteMax r
  balanceL kx x l r'

||| Retrieve the binding with the smallest key and the map
||| stripped of that binding.
||| Returns Nothing if the map is empty or deletion fails.
||| O(log n)
export
minViewWithKey :  Map k v
               -> Maybe ((k, v), Map k v)
minViewWithKey Tip =
  Nothing
minViewWithKey (Bin _ k x l r) = do
  MinView' km xm t <- minViewSure k x l r
  Just ((km, xm), t)

||| Delete and retrieve the binding with the smallest key.
||| Returns Nothing if the map is empty or deletion fails.
||| O(log n)
export
deleteFindMin :  Map k v
              -> Maybe ((k, v), Map k v)
deleteFindMin =
  minViewWithKey

||| Retrieve the binding with the largest key and the map
||| stripped of that binding.
||| Returns Nothing if the map is empty or deletion fails.
||| O(log n)
export
maxViewWithKey :  Map k v
               -> Maybe ((k, v), Map k v)
maxViewWithKey Tip =
  Nothing
maxViewWithKey (Bin _ k x l r) = do
  MaxView' km xm t <- maxViewSure k x l r
  Just ((km, xm), t)

||| Delete and retrieve the binding with the largest key.
||| Returns Nothing if the map is empty or deletion fails.
||| O(log n)
export
deleteFindMax :  Map k v
              -> Maybe ((k, v), Map k v)
deleteFindMax =
  maxViewWithKey

||| Update the value associated with the smallest key.
||| If the supplied function returns Nothing, the binding
||| is deleted.
||| Returns Nothing if balancing fails. O(log n)
export
updateMinWithKey :  (k -> v -> Maybe v)
                 -> Map k v
                 -> Maybe (Map k v)
updateMinWithKey _ Tip =
  Just Tip
updateMinWithKey f (Bin sx kx x Tip r) =
  case f kx x of
    Nothing =>
      Just r
    Just x' =>
      Just (Bin sx kx x' Tip r)
updateMinWithKey f (Bin _ kx x l r) = do
  l' <- updateMinWithKey f l
  balanceR kx x l' r

||| Update the value associated with the smallest key.
||| Returns Nothing if balancing fails. O(log n)
export
updateMin :  (v -> Maybe v)
          -> Map k v
          -> Maybe (Map k v)
updateMin f m =
  updateMinWithKey (\_, x => f x) m

||| Update the value associated with the largest key.
||| If the supplied function returns Nothing, the binding
||| is deleted.
||| Returns Nothing if balancing fails. O(log n)
export
updateMaxWithKey :  (k -> v -> Maybe v)
                 -> Map k v
                 -> Maybe (Map k v)
updateMaxWithKey _ Tip =
  Just Tip
updateMaxWithKey f (Bin sx kx x l Tip) =
  case f kx x of
    Nothing =>
      Just l
    Just x' =>
      Just (Bin sx kx x' l Tip)
updateMaxWithKey f (Bin _ kx x l r) = do
  r' <- updateMaxWithKey f r
  balanceL kx x l r'

||| Update the value associated with the largest key.
||| Returns Nothing if balancing fails. O(log n)
export
updateMax :  (v -> Maybe v)
          -> Map k v
          -> Maybe (Map k v)
updateMax f m =
  updateMaxWithKey (\_, x => f x) m

||| Retrieves the value associated with minimal key of the
||| map, and the map stripped of that element, or Nothing if passed an empty map. O(log n)
export
minView :  Map k v
        -> Maybe (v, Map k v)
minView t =
  case minViewWithKey t of
    Nothing           =>
      Nothing
    Just ((_, x), t') =>
      Just (x, t')

||| Retrieves the value associated with maximal key of the
||| map, and the map stripped of that element, or Nothing if passed an empty map. O(log n)
export
maxView :  Map k v
        -> Maybe (v, Map k v)
maxView t =
  case maxViewWithKey t of
    Nothing           =>
      Nothing
    Just ((_, x), t') =>
      Just (x, t')

--------------------------------------------------------------------------------
--          Combine
--------------------------------------------------------------------------------

||| Compute the left-biased union of two maps.
||| Prefers bindings from the first map when duplicate
||| keys are encountered.
||| Returns Nothing if balancing fails.
export
union :  Eq (Map k v)
      => Eq v
      => Ord k
      => Map k v
      -> Map k v
      -> Maybe (Map k v)
union t1 Tip =
  Just t1
union t1 (Bin _ k x Tip Tip) =
  insertR k x t1
union (Bin _ k x Tip Tip) t2 =
  insert k x t2
union Tip t2 =
  Just t2
union t1@(Bin _ k1 x1 l1 r1) t2 = do
  (l2, r2) <- split k1 t2
  l1l2 <- union l1 l2
  r1r2 <- union r1 r2
  case l1l2 == l1 && r1r2 == r1 of
    True  =>
      Just t1
    False =>
      link k1 x1 l1l2 r1r2

||| Compute the union of two maps with a combining function.
||| The function receives the value from the first map
||| followed by the value from the second map.
||| Returns Nothing if balancing fails.
export
unionWith :  Ord k
          => (v -> v -> v)
          -> Map k v
          -> Map k v
          -> Maybe (Map k v)
unionWith _ t1 Tip =
  Just t1
unionWith f t1 (Bin _ k x Tip Tip) =
  insertWithR f k x t1
unionWith f (Bin _ k x Tip Tip) t2 =
  insertWith f k x t2
unionWith _ Tip t2 =
  Just t2
unionWith f (Bin _ k1 x1 l1 r1) t2 = do
  (l2, mb, r2) <- splitLookup k1 t2
  l' <- unionWith f l1 l2
  r' <- unionWith f r1 r2
  case mb of
    Nothing =>
      link k1 x1 l' r'
    Just x2 =>
      link k1 (f x1 x2) l' r'

||| Compute the union of two maps with a combining function
||| that receives the key and both associated values.
||| Returns Nothing if balancing fails.
export
unionWithKey :  Ord k
             => (k -> v -> v -> v)
             -> Map k v
             -> Map k v
             -> Maybe (Map k v)
unionWithKey _ t1 Tip =
  Just t1
unionWithKey f t1 (Bin _ k x Tip Tip) =
  insertWithKeyR f k x t1
unionWithKey f (Bin _ k x Tip Tip) t2 =
  insertWithKey f k x t2
unionWithKey _ Tip t2 =
  Just t2
unionWithKey f (Bin _ k1 x1 l1 r1) t2 = do
  (l2, mb, r2) <- splitLookup k1 t2
  l' <- unionWithKey f l1 l2
  r' <- unionWithKey f r1 r2
  case mb of
    Nothing =>
      link k1 x1 l' r'
    Just x2 =>
      link k1 (f k1 x1 x2) l' r'

||| Compute the left-biased union of a collection of maps.
||| Returns Nothing if any union operation fails.
export
unions :  Eq (Map k v)
       => Eq v
       => Foldable f
       => Ord k
       => f (Map k v)
       -> Maybe (Map k v)
unions ts =
  Prelude.foldl
    (\acc, t => acc >>= \m => union m t)
    (Just empty)
    ts

||| Compute the union of a collection of maps using a
||| combining function.
||| Returns Nothing if any union operation fails.
export
unionsWith :  Foldable f
           => Ord k
           => (v -> v -> v)
           -> f (Map k v)
           -> Maybe (Map k v)
unionsWith f ts =
  Prelude.foldl
    (\acc, t => acc >>= \m => unionWith f m t)
    (Just empty)
    ts

--------------------------------------------------------------------------------
--          Difference
--------------------------------------------------------------------------------

||| Return bindings of the first map whose keys are not
||| present in the second map.
||| Returns Nothing if balancing fails.
export
difference :  Ord k
           => Map k a
           -> Map k b
           -> Maybe (Map k a)
difference Tip _ =
  Just Tip
difference t1 Tip =
  Just t1
difference t1 (Bin _ k _ l2 r2) = do
  (l1, r1) <- split k t1
  l1l2 <- difference l1 l2
  r1r2 <- difference r1 r2
  case size l1l2 + size r1r2 == size t1 of
    True  =>
      Just t1
    False =>
      link2 l1l2 r1r2

||| Same as difference.
||| Returns Nothing if balancing fails.
export
(\\) :  Ord k
     => Map k a
     -> Map k b
     -> Maybe (Map k a)
m1 \\ m2 =
  difference m1 m2

--------------------------------------------------------------------------------
--          Intersection
--------------------------------------------------------------------------------

||| Return bindings from the first map whose keys are
||| present in both maps.
||| Returns Nothing if balancing fails.
export
intersection :  Eq (Map k a)
             => Ord k
             => Map k a
             -> Map k b
             -> Maybe (Map k a)
intersection Tip _ =
  Just Tip
intersection _ Tip =
  Just Tip
intersection t1@(Bin _ k x l1 r1) t2 = do
  (l2, found, r2) <- splitMember k t2
  l1l2 <- intersection l1 l2
  r1r2 <- intersection r1 r2
  case found of
    True =>
      case l1l2 == l1 && r1r2 == r1 of
        True  =>
          Just t1
        False =>
          link k x l1l2 r1r2
    False =>
      link2 l1l2 r1r2

||| Compute the intersection of two maps using a function
||| to combine the values associated with common keys.
||| Returns Nothing if balancing fails.
export
intersectionWith :  Ord k
                 => (a -> b -> c)
                 -> Map k a
                 -> Map k b
                 -> Maybe (Map k c)
intersectionWith _ Tip _ =
  Just Tip
intersectionWith _ _ Tip =
  Just Tip
intersectionWith f (Bin _ k x1 l1 r1) t2 = do
  (l2, mb, r2) <- splitLookup k t2
  l' <- intersectionWith f l1 l2
  r' <- intersectionWith f r1 r2
  case mb of
    Just x2 =>
      link k (f x1 x2) l' r'
    Nothing =>
      link2 l' r'

||| Compute the intersection of two maps using a function
||| to combine common keys and their associated values.
||| Returns Nothing if balancing fails.
export
intersectionWithKey :  Ord k
                    => (k -> a -> b -> c)
                    -> Map k a
                    -> Map k b
                    -> Maybe (Map k c)
intersectionWithKey _ Tip _ =
  Just Tip
intersectionWithKey _ _ Tip =
  Just Tip
intersectionWithKey f (Bin _ k x1 l1 r1) t2 = do
  (l2, mb, r2) <- splitLookup k t2
  l' <- intersectionWithKey f l1 l2
  r' <- intersectionWithKey f r1 r2
  case mb of
    Just x2 =>
      link k (f k x1 x2) l' r'
    Nothing =>
      link2 l' r'

--------------------------------------------------------------------------------
--          Disjoint
--------------------------------------------------------------------------------

||| Check whether the key sets of two maps are disjoint.
||| Returns Nothing if an internal balancing operation fails.
export
disjoint :  Ord k
         => Map k a
         -> Map k b
         -> Maybe Bool
disjoint Tip _ =
  Just True
disjoint _ Tip =
  Just True
disjoint (Bin 1 k _ _ _) t =
  Just (k `notMember` t)
disjoint (Bin _ k _ l r) t = do
  (lt, found, gt) <- splitMember k t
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
--          Compose
--------------------------------------------------------------------------------

||| Relate the keys of one map to the values of another,
||| using the values of the former as keys for lookups
||| in the latter.
||| Returns Nothing if balancing fails.
||| O(n * log m), where m is the size of the first map.
export
compose :  Ord b
        => Map b c
        -> Map a b
        -> Maybe (Map a c)
compose bc ab =
  case null bc of
    True  =>
      Just empty
    False =>
      mapMaybe ((!?) bc) ab

--------------------------------------------------------------------------------
--          Traversal
--------------------------------------------------------------------------------

||| Map a function over all values in the map. O(n)
export
map :  (v -> w)
    -> Map k v
    -> Map k w
map _ Tip               =
  Tip
map f (Bin sx kx x l r) =
  Bin sx kx (f x) (map f l) (map f r)

||| Map a function over all values in the map. O(n)
export
mapWithKey :  (k -> v -> w)
           -> Map k v
           -> Map k w
mapWithKey _ Tip               =
  Tip
mapWithKey f (Bin sx kx x l r) =
  Bin sx kx (f kx x) (mapWithKey f l) (mapWithKey f r)

||| The function mapAccumL threads an accumulating
||| argument through the map in ascending order of keys. O(n)
export
mapAccumL :  (v -> k -> w -> (v, c))
          -> v
          -> Map k w
          -> (v, Map k c)
mapAccumL _ a Tip               =
  (a, Tip)
mapAccumL f a (Bin sx kx x l r) =
  let (a1, l') = mapAccumL f a l
      (a2, x') = f a1 kx x
      (a3, r') = mapAccumL f a2 r
    in (a3, Bin sx kx x' l' r')

||| The function mapAccumRWithKey threads an accumulating
||| argument through the map in descending order of keys. O(n)
export
mapAccumRWithKey :  (v -> k -> w -> (v, c))
                 -> v
                 -> Map k w
                 -> (v, Map k c)
mapAccumRWithKey _ a Tip               =
  (a, Tip)
mapAccumRWithKey f a (Bin sx kx x l r) =
  let (a1, r') = mapAccumRWithKey f a r
      (a2, x') = f a1 kx x
      (a3, l') = mapAccumRWithKey f a2 l
    in (a3, Bin sx kx x' l' r')

||| The function mapAccumWithKey threads an accumulating
||| argument through the map in ascending order of keys. O(n)
export
mapAccumWithKey :  (v -> k -> w -> (v, c))
                -> v
                -> Map k w
                -> (v, Map k c)
mapAccumWithKey f a t =
  mapAccumL f a t

||| The function mapAccum threads an accumulating
||| argument through the map in ascending order of keys. O(n)
export
mapAccum :  (v -> w -> (v, c))
         -> v
         -> Map k w
         -> (v, Map k c)
mapAccum f a m =
  mapAccumWithKey (\a', _, x' => f a' x') a m

--------------------------------------------------------------------------------
--          Lists
--------------------------------------------------------------------------------

||| Convert the map to a list of key/value pairs where the keys are in descending order. O(n)
export
toDescList :  Map k v
           -> List (k, v)
toDescList Tip               =
  []
toDescList t@(Bin _ _ _ _ _) =
  foldlWithKey (\xs, k, x => (k,x) :: xs) [] t

||| Convert the map to a list of key/value pairs where the keys are in ascending order. O(n)
export
toAscList :  Map k v
          -> List (k, v)
toAscList Tip               =
  []
toAscList t@(Bin _ _ _ _ _) =
  foldrWithKey (\k, x, xs => (k,x) :: xs) [] t

||| Convert the map to a list of key/value pairs.
export
toList :  Map k v
       -> List (k, v)
toList =
  toAscList

||| Build a map from a list of key/value pairs.
||| If the list contains more than one value for the same key,
||| the last value for the key is retained.
||| If the keys are strictly ascending, a linear-time
||| implementation is used.
||| Returns Nothing if balancing fails.
export
fromList :  Ord k
         => Eq v
         => Eq (Map k v)
         => List (k, v)
         -> Maybe (Map k v)
fromList [] =
  Just Tip
fromList ((kx, x) :: []) =
  Just (Bin 1 kx x Tip Tip)
fromList ((kx0, x0) :: xs0) =
  case notOrdered kx0 xs0 of
    True  =>
      fromList' (Bin 1 kx0 x0 Tip Tip) xs0
    False =>
      go 1 (Bin 1 kx0 x0 Tip Tip) xs0
  where
    notOrdered :  Ord a
               => a
               -> List (a, b)
               -> Bool
    notOrdered _ [] =
      False
    notOrdered kx ((ky, _) :: _) =
      kx >= ky
    fromList' :  Map k v
              -> List (k, v)
              -> Maybe (Map k v)
    fromList' t [] =
      Just t
    fromList' t ((k, x) :: xs) = do
      t' <- insert k x t
      fromList' t' xs
    create :  Nat
           -> List (k, v)
           -> Maybe (Map k v, List (k, v), List (k, v))
    create _ [] =
      Just (Tip, [], [])
    create s xs@((kx, x) :: xss) =
      case s == 1 of
        True =>
          case notOrdered kx xss of
            True  =>
              Just (Bin 1 kx x Tip Tip, [], xss)
            False =>
              Just (Bin 1 kx x Tip Tip, xss, [])
        False => do
          res <- assert_total $
            create (integerToNat (natToInteger s `shiftR` 1)) xs
          case res of
            (_, [], _) =>
              Just res
            (l, [(ky, y)], zs) => do
              l' <- insertMax ky y l
              Just (l', [], zs)
            (l, ys@((ky, y) :: yss), _) =>
              case notOrdered ky yss of
                True =>
                  Just (l, [], ys)
                False => do
                  (r, zs, ws) <- assert_total $
                    create
                      (integerToNat (natToInteger s `shiftR` 1))
                      yss
                  t <- link ky y l r
                  Just (t, zs, ws)
    go :  Nat
       -> Map k v
       -> List (k, v)
       -> Maybe (Map k v)
    go _ t [] =
      Just t
    go _ t ((kx, x) :: []) =
      insertMax kx x t
    go s l xs@((kx, x) :: xss) =
      case notOrdered kx xss of
        True =>
          fromList' l xs
        False => do
          (r, ys, zs) <- create s xss
          t <- link kx x l r
          case zs of
            [] =>
              assert_total $
                go
                  (integerToNat (natToInteger s `shiftL` 1))
                  t
                  ys
            _ =>
              fromList' t zs

--------------------------------------------------------------------------------
--          Keys
--------------------------------------------------------------------------------

||| Gets the keys of the map.
export
keys :  Map k v
     -> List k
keys =
  map fst . toList

--------------------------------------------------------------------------------
--          Values
--------------------------------------------------------------------------------

||| Gets the values of the map.
||| Could contain duplicates.
export
values :  Map k v
       -> List v
values =
  map snd . toList

--------------------------------------------------------------------------------
--          Interfaces
--------------------------------------------------------------------------------

export
Functor (Map k) where
  map f m = map f m

export
Foldable (Map k) where
  foldl f z = foldl f z . values
  foldr f z = foldr f z . values
  null      = null

private
Show k => Show v => Show (List (k, v)) where
  show xs = "[" ++ show' xs ++ "]"
    where
      show'' : (k, v) -> String
      show'' (k, v) = "(" ++ show k ++ ", " ++ show v ++ ")"
      show' : List (k, v) -> String
      show' Nil        = ""
      show' (x :: Nil) = show'' x
      show' (x :: xs)  = show'' x ++ ", " ++ show' xs

export
Show (List (k, v)) => Show (Map k v) where
  show m = "fromList " ++ (show $ toList m)
