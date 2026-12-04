module Set

import Hedgehog
import Data.List
import Data.Set

%hide Prelude.toList
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)

mkSet : List Integer -> Maybe (Set Integer)
mkSet =
  Data.Set.fromList

setBits : Gen (Maybe (Set Bits8))
setBits = do
  x <- list (linear 0 20) anyBits8
  pure $ Data.Set.fromList x

setBits' : Gen (Maybe (Set Bits8))
setBits' = do
  x <- list (linear 1 20) anyBits8
  pure $ Data.Set.fromList x

prop_eq_refl : Property
prop_eq_refl = property $ do
  vs <- forAll setBits >>= evalMaybe
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  vs <- forAll setBits >>= evalMaybe
  actual <- evalMaybe $ Data.Set.map id vs
  actual === vs

prop_null : Property
prop_null = property $ do
  vs <- forAll setBits >>= evalMaybe
  Data.Set.null vs === null (Data.Set.toList vs)

prop_to_list : Property
prop_to_list = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.toList s === [3, 5]

prop_to_asc_list : Property
prop_to_asc_list = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.toAscList s === [3, 5]

prop_to_desc_list : Property
prop_to_desc_list = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.toDescList s === [5, 3]

prop_from_list : Property
prop_from_list = property1 $
  (fromList [5, 3, 5]) === (fromList [5, 3])

prop_member : Property
prop_member = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.member 5 s === True

prop_notMember : Property
prop_notMember = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.notMember 5 s === False

prop_singleton : Property
prop_singleton = property1 $ do
  s <- evalMaybe $ mkSet [5]
  Data.Set.Internal.singleton 5 === s

prop_insert : Property
prop_insert = property1 $ do
  s        <- evalMaybe $ mkSet [3, 5]
  actual   <- evalMaybe $ Data.Set.insert 6 s
  expected <- evalMaybe $ mkSet [3, 5, 6]
  actual === expected

prop_delete : Property
prop_delete = property1 $ do
  s      <- evalMaybe $ mkSet [3, 5]
  actual <- evalMaybe $ Data.Set.delete 5 s
  actual === Data.Set.Internal.singleton 3

prop_union : Property
prop_union = property1 $ do
  s1       <- evalMaybe $ mkSet [5, 3]
  s2       <- evalMaybe $ mkSet [5, 7]
  actual   <- evalMaybe $ Data.Set.union s1 s2
  expected <- evalMaybe $ mkSet [5, 3, 7]
  actual === expected

prop_difference : Property
prop_difference = property1 $ do
  s1       <- evalMaybe $ mkSet [5, 3]
  s2       <- evalMaybe $ mkSet [5, 7]
  actual   <- evalMaybe $ Data.Set.difference s1 s2
  expected <- evalMaybe $ mkSet [3]
  actual === expected

prop_intersection : Property
prop_intersection = property1 $ do
  s1       <- evalMaybe $ mkSet [5, 3]
  s2       <- evalMaybe $ mkSet [5, 7]
  actual   <- evalMaybe $ Data.Set.intersection s1 s2
  expected <- evalMaybe $ mkSet [5]
  actual === expected

prop_map : Property
prop_map = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  actual <- evalMaybe $
    Data.Set.map (\x => x `shiftL` (the Nat 2)) s
  expected <- evalMaybe $ mkSet [20, 12]
  actual === expected

prop_isSubsetOf : Property
prop_isSubsetOf = property1 $ do
  s1 <- evalMaybe $ mkSet [3]
  s2 <- evalMaybe $ mkSet [5, 3]
  Data.Set.isSubsetOf s1 s2 === Just True

prop_lookupIndex : Property
prop_lookupIndex = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.lookupIndex 2 s === Nothing

prop_findIndex : Property
prop_findIndex = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.findIndex 3 s === Just 0

prop_deleteAt : Property
prop_deleteAt = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3]
  actual   <- evalMaybe $ Data.Set.deleteAt 0 s
  expected <- evalMaybe $ mkSet [5]
  actual === expected

prop_findMin : Property
prop_findMin = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.findMin s === Just 3

prop_findMax : Property
prop_findMax = property1 $ do
  s <- evalMaybe $ mkSet [5, 3]
  Data.Set.findMax s === Just 5

prop_deleteMin : Property
prop_deleteMin = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3, 7]
  actual   <- evalMaybe $ Data.Set.deleteMin s
  expected <- evalMaybe $ mkSet [5, 7]
  actual === expected

prop_deleteMax : Property
prop_deleteMax = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3, 7]
  actual   <- evalMaybe $ Data.Set.deleteMax s
  expected <- evalMaybe $ mkSet [5, 3]
  actual === expected

prop_deleteFindMin : Property
prop_deleteFindMin = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3, 10]
  expected <- evalMaybe $ mkSet [5, 10]
  Data.Set.deleteFindMin s === Just (3, expected)

prop_deleteFindMax : Property
prop_deleteFindMax = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3, 10]
  expected <- evalMaybe $ mkSet [5, 3]
  Data.Set.deleteFindMax s === Just (10, expected)

prop_minView : Property
prop_minView = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3]
  expected <- evalMaybe $ mkSet [5]
  Data.Set.minView s === Just (3, expected)

prop_maxView : Property
prop_maxView = property1 $ do
  s        <- evalMaybe $ mkSet [5, 3]
  expected <- evalMaybe $ mkSet [3]
  Data.Set.maxView s === Just (5, expected)

prop_fromList_empty : Property
prop_fromList_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.null s === True

prop_findIndex_absent : Property
prop_findIndex_absent = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.findIndex 7 s === Nothing

prop_elemAt_outOfRange : Property
prop_elemAt_outOfRange = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.elemAt 2 s === Nothing

prop_deleteAt_outOfRange : Property
prop_deleteAt_outOfRange = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.deleteAt 2 s === Nothing

prop_findMin_empty : Property
prop_findMin_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.findMin s === Nothing

prop_findMax_empty : Property
prop_findMax_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.findMax s === Nothing

prop_deleteFindMin_empty : Property
prop_deleteFindMin_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.deleteFindMin s === Nothing

prop_deleteFindMax_empty : Property
prop_deleteFindMax_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.deleteFindMax s === Nothing

prop_delete_absent : Property
prop_delete_absent = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.delete 7 s === Just s

prop_deleteMin_empty : Property
prop_deleteMin_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.deleteMin s === Just s

prop_deleteMax_empty : Property
prop_deleteMax_empty = property1 $ do
  s <- evalMaybe $ mkSet []
  Data.Set.deleteMax s === Just s

prop_insert_existing : Property
prop_insert_existing = property1 $ do
  s <- evalMaybe $ mkSet [3, 5]
  Data.Set.insert 5 s === Just s

prop_map_duplicates : Property
prop_map_duplicates = property1 $ do
  s <- evalMaybe $ mkSet [1, 2, 3, 4, 5]
  actual <- evalMaybe $
    Data.Set.map (const (the Integer 0)) s
  Data.Set.toAscList actual === [0]
  Data.Set.Internal.size actual === 1
  Data.Set.member 0 actual === True

prop_map_reverse_order : Property
prop_map_reverse_order = property1 $ do
  s <- evalMaybe $ mkSet [1, 2, 3, 4, 5]
  actual <- evalMaybe $ Data.Set.map negate s
  Data.Set.toAscList actual === [-5, -4, -3, -2, -1]
  Data.Set.Internal.size actual === 5
  Data.Set.member (-5) actual === True
  Data.Set.member (-1) actual === True
  Data.Set.member 1 actual === False

prop_insert_member : Property
prop_insert_member = property $ do
  s <- forAll setBits >>= evalMaybe
  x <- forAll anyBits8
  s' <- evalMaybe $ Data.Set.insert x s
  Data.Set.member x s' === True

prop_delete_member : Property
prop_delete_member = property $ do
  s <- forAll setBits >>= evalMaybe
  x <- forAll anyBits8
  s' <- evalMaybe $ Data.Set.delete x s
  Data.Set.member x s' === False

prop_insert_delete : Property
prop_insert_delete = property $ do
  s <- forAll setBits >>= evalMaybe
  x <- forAll anyBits8
  expected <- evalMaybe $ Data.Set.delete x s
  inserted <- evalMaybe $ Data.Set.insert x s
  actual   <- evalMaybe $ Data.Set.delete x inserted
  actual === expected

prop_union_commutative : Property
prop_union_commutative = property $ do
  s1 <- forAll setBits >>= evalMaybe
  s2 <- forAll setBits >>= evalMaybe
  actual   <- evalMaybe $ Data.Set.union s1 s2
  expected <- evalMaybe $ Data.Set.union s2 s1
  actual === expected

prop_intersection_commutative : Property
prop_intersection_commutative = property $ do
  s1 <- forAll setBits >>= evalMaybe
  s2 <- forAll setBits >>= evalMaybe
  actual   <- evalMaybe $ Data.Set.intersection s1 s2
  expected <- evalMaybe $ Data.Set.intersection s2 s1
  actual === expected

prop_union_intersection_size : Property
prop_union_intersection_size = property $ do
  s1 <- forAll setBits >>= evalMaybe
  s2 <- forAll setBits >>= evalMaybe
  u <- evalMaybe $ Data.Set.union s1 s2
  i <- evalMaybe $ Data.Set.intersection s1 s2
  let su = Data.Set.Internal.size u
      si = Data.Set.Internal.size i
      sa = Data.Set.Internal.size s1
      sb = Data.Set.Internal.size s2
  su === length (Data.Set.toList u)
  si === length (Data.Set.toList i)
  sa === length (Data.Set.toList s1)
  sb === length (Data.Set.toList s2)
  su + si === sa + sb

prop_eq_different_shapes : Property
prop_eq_different_shapes = property1 $ do
  s1 <- evalMaybe $ mkSet [0]
  s2 <- evalMaybe $ mkSet [1]
  l <- evalMaybe $ Data.Set.insert 1 s1
  r <- evalMaybe $ Data.Set.insert 0 s2
  l === r

prop_ord_different_shapes : Property
prop_ord_different_shapes = property1 $ do
  s1 <- evalMaybe $ mkSet [0]
  s2 <- evalMaybe $ mkSet [1]
  l <- evalMaybe $ Data.Set.insert 1 s1
  r <- evalMaybe $ Data.Set.insert 0 s2
  compare l r === EQ

prop_eq_ord_consistency : Property
prop_eq_ord_consistency = property $ do
  s1 <- forAll setBits >>= evalMaybe
  s2 <- forAll setBits >>= evalMaybe
  (s1 == s2) === (compare s1 s2 == EQ)

prop_eq_extensional : Property
prop_eq_extensional = property $ do
  s1 <- forAll setBits >>= evalMaybe
  s2 <- forAll setBits >>= evalMaybe
  (s1 == s2) ===
    (Data.Set.toAscList s1 == Data.Set.toAscList s2)

prop_mapMonotonic : Property
prop_mapMonotonic = property $ do
  s <- forAll setBits >>= evalMaybe
  let f : Bits8 -> Integer
      f x = cast x + 1
  let actual = Data.Set.mapMonotonic f s
  expected <- evalMaybe $ Data.Set.map f s
  actual === expected

export
props : Group
props = MkGroup "Set"
  [ ("prop_eq_refl", prop_eq_refl)
  , ("prop_map_id", prop_map_id)
  , ("prop_null", prop_null)
  , ("prop_from_list", prop_from_list)
  , ("prop_to_list", prop_to_list)
  , ("prop_to_asc_list", prop_to_asc_list)
  , ("prop_to_desc_list", prop_to_desc_list)
  , ("prop_member", prop_member)
  , ("prop_notMember", prop_notMember)
  , ("prop_singleton", prop_singleton)
  , ("prop_insert", prop_insert)
  , ("prop_delete", prop_delete)
  , ("prop_union", prop_union)
  , ("prop_difference", prop_difference)
  , ("prop_intersection", prop_intersection)
  , ("prop_map", prop_map)
  , ("prop_isSubsetOf", prop_isSubsetOf)
  , ("prop_lookupIndex", prop_lookupIndex)
  , ("prop_findIndex", prop_findIndex)
  , ("prop_deleteAt", prop_deleteAt)
  , ("prop_findMin", prop_findMin)
  , ("prop_findMax", prop_findMax)
  , ("prop_deleteMin", prop_deleteMin)
  , ("prop_deleteMax", prop_deleteMax)
  , ("prop_deleteFindMin", prop_deleteFindMin)
  , ("prop_deleteFindMax", prop_deleteFindMax)
  , ("prop_minView", prop_minView)
  , ("prop_maxView", prop_maxView)
  , ("prop_fromList_empty", prop_fromList_empty)
  , ("prop_findIndex_absent", prop_findIndex_absent)
  , ("prop_elemAt_outOfRange", prop_elemAt_outOfRange)
  , ("prop_deleteAt_outOfRange", prop_deleteAt_outOfRange)
  , ("prop_findMin_empty", prop_findMin_empty)
  , ("prop_findMax_empty", prop_findMax_empty)
  , ("prop_deleteFindMin_empty", prop_deleteFindMin_empty)
  , ("prop_deleteFindMax_empty", prop_deleteFindMax_empty)
  , ("prop_delete_absent", prop_delete_absent)
  , ("prop_deleteMin_empty", prop_deleteMin_empty)
  , ("prop_deleteMax_empty", prop_deleteMax_empty)
  , ("prop_insert_existing", prop_insert_existing)
  , ("prop_map_duplicates", prop_map_duplicates)
  , ("prop_map_reverse_order", prop_map_reverse_order)
  , ("prop_insert_member", prop_insert_member)
  , ("prop_delete_member", prop_delete_member)
  , ("prop_insert_delete", prop_insert_delete)
  , ("prop_union_commutative", prop_union_commutative)
  , ("prop_intersection_commutative", prop_intersection_commutative)
  , ("prop_union_intersection_size", prop_union_intersection_size)
  , ("prop_eq_different_shapes", prop_eq_different_shapes)
  , ("prop_ord_different_shapes", prop_ord_different_shapes)
  , ("prop_eq_ord_consistency", prop_eq_ord_consistency)
  , ("prop_eq_extensional", prop_eq_extensional)
  , ("prop_mapMonotonic", prop_mapMonotonic)
  ]
