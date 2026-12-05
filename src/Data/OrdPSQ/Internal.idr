||| Ordered Priority Search Queue Internals
module Data.OrdPSQ.Internal

import Data.List
import Data.String
import Derive.Prelude

%default total
%language ElabReflection

--------------------------------------------------------------------------------
--          Elem
--------------------------------------------------------------------------------

public export
Size : Type
Size = Nat

||| Elem k p v binds the key k to the value v with priority p.
public export
data Elem : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkElem :  k
         -> p
         -> v
         -> Elem k p v

%runElab derive "Elem" [Eq,Ord,Show]

namespace Elem
  export
  foldr :  (a -> b -> b)
        -> b
        -> Elem k p a
        -> b
  foldr f z (MkElem _ _ v) =
    f v z

  export
  foldl :  (b -> a -> b)
        -> b
        -> Elem k p a
        -> b
  foldl f z (MkElem _ _ v) =
    f z v

  export
  map :  (a -> b)
      -> Elem k p a
      -> Elem k p b
  map f (MkElem k p v) =
    MkElem k p (f v)

export
Functor (Elem k p) where
  map f v = map f v

export
Foldable (Elem k p) where
  foldr f z = Data.OrdPSQ.Internal.Elem.foldr f z
  foldl f z = Data.OrdPSQ.Internal.Elem.foldl f z

export
Traversable (Elem k p) where
  traverse f (MkElem k p v) =
    MkElem k p <$> f v

--------------------------------------------------------------------------------
--          LTree
--------------------------------------------------------------------------------

public export
data LTree : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  Start  :  LTree k p v
  LLoser :  Size
         -> Elem k p v
         -> LTree k p v
         -> k            -- split key
         -> LTree k p v
         -> LTree k p v
  RLoser :  Size
         -> Elem k p v
         -> LTree k p v
         -> k            -- split key
         -> LTree k p v
         -> LTree k p v

%runElab derive "LTree" [Eq,Ord,Show]

namespace LTree
  export
  foldr :  (a -> b -> b)
        -> b
        -> LTree k p a
        -> b
  foldr f z Start              =
    z
  foldr f z (LLoser _ e l _ r) =
    foldr f (Prelude.foldr f (foldr f z r) e) l
  foldr f z (RLoser _ e l _ r) =
    foldr f (Prelude.foldr f (foldr f z r) e) l

  export
  foldl :  (b -> a -> b)
        -> b
        -> LTree k p a
        -> b
  foldl f z Start              =
    z
  foldl f z (LLoser _ e l _ r) =
    foldl f (Prelude.foldl f (foldl f z l) e) r
  foldl f z (RLoser _ e l _ r) =
    foldl f (Prelude.foldl f (foldl f z l) e) r

  export
  map :  (a -> b)
      -> LTree k p a
      -> LTree k p b
  map _ Start              =
    Start
  map f (LLoser s e l k r) =
    LLoser s (map f e) (map f l) k (map f r)
  map f (RLoser s e l k r) =
    RLoser s (map f e) (map f l) k (map f r)

export
Functor (LTree k p) where
  map f v = map f v

export
Foldable (LTree k p) where
  foldr f z = Data.OrdPSQ.Internal.LTree.foldr f z
  foldl f z = Data.OrdPSQ.Internal.LTree.foldl f z

export
Traversable (LTree k p) where
  traverse _ Start =
    pure Start
  traverse f (LLoser s e l k r) =
    [| (\l', e', r' => LLoser s e' l' k r')
         (traverse f l)
         (traverse f e)
         (traverse f r) |]
  traverse f (RLoser s e l k r) =
    [| (\l', e', r' => RLoser s e' l' k r')
         (traverse f l)
         (traverse f e)
         (traverse f r) |]

--------------------------------------------------------------------------------
--          OrdPSQ
--------------------------------------------------------------------------------

||| An OrdPSQ uses the Ord instance of the key type to build a priority search queue.
||| It is a mapping from keys k to priorities p and values v.
public export
data OrdPSQ : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  Void   :  OrdPSQ k p v
  Winner :  Elem k p v
         -> LTree k p v
         -> k
         -> OrdPSQ k p v

%runElab derive "OrdPSQ" [Show]

--------------------------------------------------------------------------------
--          Utility functions
--------------------------------------------------------------------------------

private
elemToTuple : Elem k p v -> (k, p, v)
elemToTuple (MkElem k p v) =
  (k, p, v)

private
collectLosers :  LTree k p v
              -> List (k, p, v)
              -> List (k, p, v)
collectLosers Start acc =
  acc
collectLosers (LLoser _ e l _ r) acc =
  collectLosers l (elemToTuple e :: collectLosers r acc)
collectLosers (RLoser _ e l _ r) acc =
  collectLosers l (elemToTuple e :: collectLosers r acc)

private
bindings : OrdPSQ k p v -> List (k, p, v)
bindings Void =
  []
bindings (Winner e t _) =
  elemToTuple e :: collectLosers t []

private
orderedBindings :  Ord k
                => OrdPSQ k p v
                -> List (k, p, v)
orderedBindings =
  sortBy (\(k1, _, _), (k2, _, _) => compare k1 k2)
    . bindings

--------------------------------------------------------------------------------
--          Balancing Internals
--------------------------------------------------------------------------------

||| Balance factor
||| Has to be greater than 3.75 (see Hinze's paper).
private
omega : Nat
omega = 4

||| When priorities are equal, the tree with the lowest key wins. This is
||| important to have a deterministic `==`, which requires on `minView` pulling
||| out the elements in the right order.
private
beats :  Ord k
      => Ord p
      => (p, k)
      -> (p, k)
      -> Bool
beats (p, k) (p', k') =
  p < p' || (p == p' && k < k')

export
size' :  LTree p k v
      -> Size
size' Start              =
  0
size' (LLoser s _ _ _ _) =
  s
size' (RLoser s _ _ _ _) =
  s

--------------------------------------------------------------------------------
--          Interfaces
--------------------------------------------------------------------------------

public export
(Ord k, Eq p, Eq v) => Eq (OrdPSQ k p v) where
  Void == Void =
    True
  q1@(Winner _ t1 _) == q2@(Winner _ t2 _) =
    size' t1 == size' t2 &&
    orderedBindings q1 == orderedBindings q2
  _ == _ =
    False

public export
(Ord k, Ord p, Ord v) => Ord (OrdPSQ k p v) where
  compare q1 q2 =
    compare (orderedBindings q1) (orderedBindings q2)

--------------------------------------------------------------------------------
--          Balancing Internals
--------------------------------------------------------------------------------

private
left :  LTree k p v
     -> Maybe (LTree k p v)
left Start               =
  Nothing
left (LLoser _ _ tl _ _) =
  Just tl
left (RLoser _ _ tl _ _) =
  Just tl

private
right :  LTree k p v
      -> Maybe (LTree k p v)
right Start               =
  Nothing
right (LLoser _ _ _ _ tr) =
  Just tr
right (RLoser _ _ _ _ tr) =
  Just tr

export
maxKey :  OrdPSQ k p v
       -> Maybe k
maxKey Void           =
  Nothing
maxKey (Winner _ _ m) =
  Just m

private
lLoser :  k
       -> p
       -> v
       -> LTree k p v
       -> k
       -> LTree k p v
       -> LTree k p v
lLoser k p v tl m tr =
  LLoser (1 + size' tl + size' tr) (MkElem k p v) tl m tr

private
rLoser :  k
       -> p
       -> v
       -> LTree k p v
       -> k
       -> LTree k p v
       -> LTree k p v
rLoser k p v tl m tr =
  RLoser (1 + size' tl + size' tr) (MkElem k p v) tl m tr

private
lSingleLeft :  Ord k
            => Ord p
            => k
            -> p
            -> v
            -> LTree k p v
            -> k
            -> LTree k p v
            -> Maybe (LTree k p v)
lSingleLeft k1 p1 v1 t1 m1 (LLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  case (p1, k1) `beats` (p2, k2) of
    True  =>
      Just (lLoser k1 p1 v1 (rLoser k2 p2 v2 t1 m1 t2) m2 t3)
    False =>
      Just (lLoser k2 p2 v2 (lLoser k1 p1 v1 t1 m1 t2) m2 t3)
lSingleLeft k1 p1 v1 t1 m1 (RLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  Just (rLoser k2 p2 v2 (lLoser k1 p1 v1 t1 m1 t2) m2 t3)
lSingleLeft _  _  _  _  _  _                                     =
  Nothing

private
rSingleLeft :  k
            -> p
            -> v
            -> LTree k p v
            -> k
            -> LTree k p v
            -> Maybe (LTree k p v)
rSingleLeft k1 p1 v1 t1 m1 (LLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  Just (rLoser k1 p1 v1 (rLoser k2 p2 v2 t1 m1 t2) m2 t3)
rSingleLeft k1 p1 v1 t1 m1 (RLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  Just (rLoser k2 p2 v2 (rLoser k1 p1 v1 t1 m1 t2) m2 t3)
rSingleLeft _  _  _  _  _  _                                     =
  Nothing

private
lSingleRight :  k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
lSingleRight k1 p1 v1 (LLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  Just (lLoser k2 p2 v2 t1 m1 (lLoser k1 p1 v1 t2 m2 t3))
lSingleRight k1 p1 v1 (RLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  Just (lLoser k1 p1 v1 t1 m1 (lLoser k2 p2 v2 t2 m2 t3))
lSingleRight _  _  _  _                                     _  _  =
  Nothing

private
rSingleRight :  Ord k
             => Ord p
             => k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
rSingleRight k1 p1 v1 (LLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  Just (lLoser k2 p2 v2 t1 m1 (rLoser k1 p1 v1 t2 m2 t3))
rSingleRight k1 p1 v1 (RLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  case (p1, k1) `beats` (p2, k2) of
    True  =>
      Just (rLoser k1 p1 v1 t1 m1 (lLoser k2 p2 v2 t2 m2 t3))
    False =>
      Just (rLoser k2 p2 v2 t1 m1 (rLoser k1 p1 v1 t2 m2 t3))
rSingleRight _  _  _  _                                     _  _  =
  Nothing

private
lDoubleLeft :  Ord k
            => Ord p
            => k
            -> p
            -> v
            -> LTree k p v
            -> k
            -> LTree k p v
            -> Maybe (LTree k p v)
lDoubleLeft k1 p1 v1 t1 m1 (LLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  case (lSingleRight k2 p2 v2 t2 m2 t3) of
    Nothing           =>
      Nothing
    Just lsingleright =>
      lSingleLeft k1 p1 v1 t1 m1 lsingleright
lDoubleLeft k1 p1 v1 t1 m1 (RLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  case (rSingleRight k2 p2 v2 t2 m2 t3) of
    Nothing           =>
      Nothing
    Just rsingleright =>
      lSingleLeft k1 p1 v1 t1 m1 rsingleright
lDoubleLeft _  _  _  _  _  _                                     =
  Nothing

private
lDoubleRight :  Ord k
             => Ord p
             => k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
lDoubleRight k1 p1 v1 (LLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  case (lSingleLeft k2 p2 v2 t1 m1 t2) of
    Nothing          =>
      Nothing
    Just lsingleleft =>
      lSingleRight k1 p1 v1 lsingleleft m2 t3
lDoubleRight k1 p1 v1 (RLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  case (rSingleLeft k2 p2 v2 t1 m1 t2) of
    Nothing          =>
      Nothing
    Just rsingleleft =>
      lSingleRight k1 p1 v1 rsingleleft m2 t3
lDoubleRight _  _  _  _                                     _  _  =
  Nothing

private
rDoubleLeft :  Ord k
            => Ord p
            => k
            -> p
            -> v
            -> LTree k p v
            -> k
            -> LTree k p v
            -> Maybe (LTree k p v)
rDoubleLeft k1 p1 v1 t1 m1 (LLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  case (lSingleRight k2 p2 v2 t2 m2 t3) of
    Nothing           =>
      Nothing
    Just lsingleright =>
      rSingleLeft k1 p1 v1 t1 m1 lsingleright
rDoubleLeft k1 p1 v1 t1 m1 (RLoser _ (MkElem k2 p2 v2) t2 m2 t3) =
  case (rSingleRight k2 p2 v2 t2 m2 t3) of
    Nothing           =>
      Nothing
    Just rsingleright =>
      rSingleLeft k1 p1 v1 t1 m1 rsingleright
rDoubleLeft _  _  _  _  _  _                                     =
  Nothing

private
rDoubleRight :  Ord k
             => Ord p
             => k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
rDoubleRight k1 p1 v1 (LLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  case (lSingleLeft k2 p2 v2 t1 m1 t2) of
    Nothing          =>
      Nothing
    Just lsingleleft =>
      rSingleRight k1 p1 v1 lsingleleft m2 t3
rDoubleRight k1 p1 v1 (RLoser _ (MkElem k2 p2 v2) t1 m1 t2) m2 t3 =
  case (rSingleLeft k2 p2 v2 t1 m1 t2) of
    Nothing          =>
      Nothing
    Just rsingleleft =>
      rSingleRight k1 p1 v1 rsingleleft m2 t3
rDoubleRight _  _  _  _                                     _  _  =
  Nothing

private
lBalanceLeft :  Ord k
             => Ord p
             => k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
lBalanceLeft  k p v l m r =
  case (left r, right r) of
    (Nothing, Nothing)        =>
      Nothing
    (Nothing, _)              =>
      Nothing
    (_, Nothing)              =>
      Nothing
    (Just leftr, Just rightr) =>
      case size' leftr < size' rightr of
        True  =>
          lSingleLeft k p v l m r
        False =>
          lDoubleLeft k p v l m r

private
lBalanceRight :  Ord k
              => Ord p
              => k
              -> p
              -> v
              -> LTree k p v
              -> k
              -> LTree k p v
              -> Maybe (LTree k p v)
lBalanceRight k p v l m r =
  case (left l, right l) of
    (Nothing, Nothing)        =>
      Nothing
    (Nothing, _)              =>
      Nothing
    (_, Nothing)              =>
      Nothing
    (Just leftl, Just rightl) =>
      case size' leftl > size' rightl of
        True  =>
          lSingleRight k p v l m r
        False =>
          lDoubleRight k p v l m r

private
rBalanceLeft :  Ord k
             => Ord p
             => k
             -> p
             -> v
             -> LTree k p v
             -> k
             -> LTree k p v
             -> Maybe (LTree k p v)
rBalanceLeft  k p v l m r =
  case (left r, right r) of
    (Nothing, Nothing)        =>
      Nothing
    (Nothing, _)              =>
      Nothing
    (_, Nothing)              =>
      Nothing
    (Just leftr, Just rightr) =>
      case size' leftr < size' rightr of
        True  =>
          rSingleLeft k p v l m r
        False =>
          rDoubleLeft k p v l m r

private
rBalanceRight :  Ord k
              => Ord p
              => k
              -> p
              -> v
              -> LTree k p v
              -> k
              -> LTree k p v
              -> Maybe (LTree k p v)
rBalanceRight k p v l m r =
  case (left l, right l) of
    (Nothing, Nothing)        =>
      Nothing
    (Nothing, _)              =>
      Nothing
    (_, Nothing)              =>
      Nothing
    (Just leftl, Just rightl) =>
      case size' leftl > size' rightl of
        True  =>
          rSingleRight k p v l m r
        False =>
          rDoubleRight k p v l m r

private
lBalance :  Ord k
         => Ord p
         => k
         -> p
         -> v
         -> LTree k p v
         -> k
         -> LTree k p v
         -> Maybe (LTree k p v)
lBalance k p v Start m r     =
  Just (lLoser k p v Start m r)
lBalance k p v l     m Start =
  Just (lLoser k p v l m Start)
lBalance k p v l     m r     =
  case size' r > omega * size' l of
    True  =>
      lBalanceLeft k p v l m r
    False =>
      case size' l > omega * size' r of
        True  =>
          lBalanceRight k p v l m r
        False =>
          Just (lLoser k p v l m r)

private
rBalance :  Ord k
         => Ord p
         => k
         -> p
         -> v
         -> LTree k p v
         -> k
         -> LTree k p v
         -> Maybe (LTree k p v)
rBalance k p v Start m r     =
  Just (rLoser k p v Start m r)
rBalance k p v l     m Start =
  Just (rLoser k p v l m Start)
rBalance k p v l     m r     =
  case size' r > omega * size' l of
    True  =>
      rBalanceLeft k p v l m r
    False =>
      case size' l > omega * size' r of
        True  =>
          rBalanceRight k p v l m r
        False =>
          Just (rLoser k p v l m r)

--------------------------------------------------------------------------------
--          Tournament View
--------------------------------------------------------------------------------

public export
data TourView : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  Null   :  TourView k p v
  Single :  Elem k p v
         -> TourView k p v
  Play   :  OrdPSQ k p v
         -> OrdPSQ k p v
         -> TourView k p v

%runElab derive "TourView" [Show]

public export
(Ord k, Eq p, Eq v) => Eq (TourView k p v) where
  Null == Null =
    True
  (Single e1) == (Single e2) =
    e1 == e2
  (Play l1 r1) == (Play l2 r2) =
    l1 == l2 && r1 == r2
  _ == _ =
    False

public export
(Ord k, Ord p, Ord v) => Ord (TourView k p v) where
  compare Null Null =
    EQ
  compare Null _ =
    LT
  compare _ Null =
    GT
  compare (Single e1) (Single e2) =
    compare e1 e2
  compare (Single _) (Play _ _) =
    LT
  compare (Play _ _) (Single _) =
    GT
  compare (Play l1 r1) (Play l2 r2) =
    case compare l1 l2 of
      EQ  => compare r1 r2
      res => res

export
tourView :  OrdPSQ k p v
         -> TourView k p v
tourView Void                                =
  Null
tourView (Winner e Start _)                  =
  Single e
tourView (Winner e (RLoser _ e' tl m tr) m') =
  Winner e tl m `Play` Winner e' tr m'
tourView (Winner e (LLoser _ e' tl m tr) m') =
  Winner e' tl m `Play` Winner e tr m'

||| Take two pennants and returns a new pennant that is the union of
||| the two with the precondition that the keys in the first tree are
||| strictly smaller than the keys in the second tree.
export
play :  Ord k
     => Ord p
     => OrdPSQ k p v
     -> OrdPSQ k p v
     -> Maybe (OrdPSQ k p v)
Void                          `play` t'                                  =
  Just t'
t                             `play` Void                                =
  Just t
(Winner e@(MkElem k p v) t m) `play` (Winner e'@(MkElem k' p' v') t' m') =
  case (p, k) `beats` (p', k') of
    True  =>
      case (rBalance k' p' v' t m t') of
        Nothing       =>
          Nothing
        Just rbalance =>
          Just (Winner e rbalance m')
    False =>
      case (lBalance k p v t m t') of
        Nothing       =>
          Nothing
        Just lbalance =>
          Just (Winner e' lbalance m')
