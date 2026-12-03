module Map

import Hedgehog
import Data.List
import Data.Map

%hide Prelude.toList
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)

mkMap :  List (Nat, Integer)
      -> Maybe (Map Nat Integer)
mkMap =
  Data.Map.fromList

mapBits : Gen (Maybe (Map Bits8 Bits8))
mapBits = do
  x <- list (linear 0 20) anyBits8
  y <- list (linear 0 20) anyBits8
  pure $ Data.Map.fromList $ zip x y

mapBits' : Gen (Maybe (Map Bits8 Bits8))
mapBits' = do
  x <- list (linear 1 20) anyBits8
  y <- list (linear 1 20) anyBits8
  pure $ Data.Map.fromList $ zip x y

prop_eq_refl : Property
prop_eq_refl = property $ do
  vs <- forAll mapBits
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  vs <- forAll mapBits
  vs === map id vs

prop_null : Property
prop_null = property $ do
  vs <- forAll mapBits >>= evalMaybe
  Data.Map.null vs === null (Data.Map.toList vs)

prop_to_list : Property
prop_to_list = property1 $ do
  m <- evalMaybe $ mkMap [(5, 0), (3, 1)]
  Data.Map.toList m === [(3, 1), (5, 0)]

prop_to_asc_list : Property
prop_to_asc_list = property1 $ do
  m <- evalMaybe $ mkMap [(5, 0), (3, 1)]
  Data.Map.toAscList m === [(3, 1), (5, 0)]

prop_to_desc_list : Property
prop_to_desc_list = property1 $ do
  m <- evalMaybe $ mkMap [(5, 0), (3, 1)]
  Data.Map.toDescList m === [(5, 0), (3, 1)]

prop_from_list : Property
prop_from_list = property1 $
  (fromList [(5, 0), (3, 1), (5, 2)]) === (fromList [(5, 2), (3, 1)])

prop_member : Property
prop_member = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.member 5 m === True

prop_notMember : Property
prop_notMember = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.notMember 5 m === False

prop_singleton : Property
prop_singleton = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1)]
  Data.Map.Internal.singleton 5 1 === m

prop_insert : Property
prop_insert = property1 $ do
  m        <- evalMaybe $ mkMap [(3, 1), (5, 0)]
  actual   <- evalMaybe $ Data.Map.insert 5 1 m
  expected <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  actual === expected

prop_delete : Property
prop_delete = property1 $ do
  m      <- evalMaybe $ mkMap [(3, 1), (5, 0)]
  actual <- evalMaybe $ Data.Map.delete 5 m
  actual === Data.Map.Internal.singleton 3 1

prop_adjust : Property
prop_adjust = property1 $ do
  m        <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  expected <- evalMaybe $ mkMap [(3, 1), (5, 4)]
  Data.Map.adjust (\a => a `shiftL` (the Nat 2)) 5 m === expected

prop_update : Property
prop_update = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  actual <- evalMaybe $
    Data.Map.update
      (\a =>
        case a == 1 of
          True  => Just (a `shiftL` (the Nat 2))
          False => Nothing)
      5
      m
  expected <- evalMaybe $ mkMap [(3, 1), (5, 4)]
  actual === expected

prop_alterF : Property
prop_alterF = property1 $ do
  m        <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  actual   <- evalMaybe $ Data.Map.alter (\_ => Nothing) 5 m
  expected <- evalMaybe $ mkMap [(3, 1)]
  actual === expected

prop_alterG : Property
prop_alterG = property1 $ do
  m        <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  actual   <- evalMaybe $ Data.Map.alter (\_ => Just 4) 5 m
  expected <- evalMaybe $ mkMap [(3, 1), (5, 4)]
  actual === expected

prop_union : Property
prop_union = property1 $ do
  m1       <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  m2       <- evalMaybe $ mkMap [(5, 2), (7, 1)]
  actual   <- evalMaybe $ Data.Map.union m1 m2
  expected <- evalMaybe $ mkMap [(5, 1), (3, 1), (7, 1)]
  actual === expected

prop_difference : Property
prop_difference = property1 $ do
  m1       <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  m2       <- evalMaybe $ mkMap [(5, 2), (7, 1)]
  actual   <- evalMaybe $ Data.Map.difference m1 m2
  expected <- evalMaybe $ mkMap [(3, 1)]
  actual === expected

prop_intersection : Property
prop_intersection = property1 $ do
  m1       <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  m2       <- evalMaybe $ mkMap [(5, 2), (7, 1)]
  actual   <- evalMaybe $ Data.Map.intersection m1 m2
  expected <- evalMaybe $ mkMap [(5, 1)]
  actual === expected

prop_map : Property
prop_map = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  expected <- evalMaybe $ mkMap [(5, 4), (3, 4)]
  map (\x => x `shiftL` (the Nat 2)) m === expected

prop_isSubmapOf : Property
prop_isSubmapOf = property1 $ do
  m1 <- evalMaybe $ mkMap [(3, 1)]
  m2 <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.isSubmapOf m1 m2 === Just True

prop_lookupIndex : Property
prop_lookupIndex = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.lookupIndex 2 m === Nothing

prop_lookupLT : Property
prop_lookupLT = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.lookupLT 3 m === Nothing

prop_lookupGT : Property
prop_lookupGT = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.lookupGT 4 m === Just (5, 1)

prop_lookupLE : Property
prop_lookupLE = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.lookupLE 2 m === Nothing

prop_lookupGE : Property
prop_lookupGE = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.lookupGE 3 m === Just (3, 1)

prop_findIndex : Property
prop_findIndex = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.findIndex 3 m === Just 0

prop_updateAt : Property
prop_updateAt = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual   <- evalMaybe $ Data.Map.updateAt (\_, _ => Just 4) 0 m
  expected <- evalMaybe $ mkMap [(5, 1), (3, 4)]
  actual === expected

prop_deleteAt : Property
prop_deleteAt = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual   <- evalMaybe $ Data.Map.deleteAt 0 m
  expected <- evalMaybe $ mkMap [(5, 1)]
  actual === expected

prop_findMin : Property
prop_findMin = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.findMin m === Just (3, 1)

prop_findMax : Property
prop_findMax = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.findMax m === Just (5, 1)

prop_deleteMin : Property
prop_deleteMin = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1), (7, 1)]
  actual   <- evalMaybe $ Data.Map.deleteMin m
  expected <- evalMaybe $ mkMap [(5, 1), (7, 1)]
  actual === expected

prop_deleteMax : Property
prop_deleteMax = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1), (7, 1)]
  actual   <- evalMaybe $ Data.Map.deleteMax m
  expected <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual === expected

prop_deleteFindMin : Property
prop_deleteFindMin = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1), (10, 1)]
  expected <- evalMaybe $ mkMap [(5, 1), (10, 1)]
  Data.Map.deleteFindMin m === Just ((3, 1), expected)

prop_deleteFindMax : Property
prop_deleteFindMax = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1), (10, 1)]
  expected <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  Data.Map.deleteFindMax m === Just ((10, 1), expected)

prop_updateMin : Property
prop_updateMin = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual <- evalMaybe $
    Data.Map.updateMin (\a => Just $ a `shiftL` (the Nat 2)) m
  expected <- evalMaybe $ mkMap [(5, 1), (3, 4)]
  actual === expected

prop_updateMax : Property
prop_updateMax = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual <- evalMaybe $
    Data.Map.updateMax (\a => Just $ a `shiftL` (the Nat 2)) m
  expected <- evalMaybe $ mkMap [(5, 4), (3, 1)]
  actual === expected

prop_updateMinWithKey : Property
prop_updateMinWithKey = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual <- evalMaybe $
    Data.Map.updateMinWithKey
      (\k, a => Just $ (a `shiftL` (the Nat 2)) `shiftL` k)
      m
  expected <- evalMaybe $ mkMap [(5, 1), (3, 32)]
  actual === expected

prop_updateMaxWithKey : Property
prop_updateMaxWithKey = property1 $ do
  m <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  actual <- evalMaybe $
    Data.Map.updateMaxWithKey
      (\k, a => Just $ (a `shiftL` (the Nat 2)) `shiftL` k)
      m
  expected <- evalMaybe $ mkMap [(5, 128), (3, 1)]
  actual === expected

prop_minView : Property
prop_minView = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  expected <- evalMaybe $ mkMap [(5, 1)]
  Data.Map.minView m === Just (1, expected)

prop_maxView : Property
prop_maxView = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  expected <- evalMaybe $ mkMap [(3, 1)]
  Data.Map.maxView m === Just (1, expected)

prop_minViewWithKey : Property
prop_minViewWithKey = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  expected <- evalMaybe $ mkMap [(5, 1)]
  Data.Map.minViewWithKey m === Just ((3, 1), expected)

prop_maxViewWithKey : Property
prop_maxViewWithKey = property1 $ do
  m        <- evalMaybe $ mkMap [(5, 1), (3, 1)]
  expected <- evalMaybe $ mkMap [(3, 1)]
  Data.Map.maxViewWithKey m === Just ((5, 1), expected)

prop_fromList_empty : Property
prop_fromList_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.null m === True

prop_find_absent : Property
prop_find_absent = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.find 7 m === Nothing

prop_findIndex_absent : Property
prop_findIndex_absent = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.findIndex 7 m === Nothing

prop_elemAt_outOfRange : Property
prop_elemAt_outOfRange = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.elemAt 2 m === Nothing

prop_updateAt_outOfRange : Property
prop_updateAt_outOfRange = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.updateAt (\_, _ => Just 4) 2 m === Nothing

prop_deleteAt_outOfRange : Property
prop_deleteAt_outOfRange = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.deleteAt 2 m === Nothing

prop_findMin_empty : Property
prop_findMin_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.findMin m === Nothing

prop_findMax_empty : Property
prop_findMax_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.findMax m === Nothing

prop_deleteFindMin_empty : Property
prop_deleteFindMin_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.deleteFindMin m === Nothing

prop_deleteFindMax_empty : Property
prop_deleteFindMax_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.deleteFindMax m === Nothing

prop_delete_absent : Property
prop_delete_absent = property1 $ do
  m <- evalMaybe $ mkMap [(3, 1), (5, 1)]
  Data.Map.delete 7 m === Just m

prop_deleteMin_empty : Property
prop_deleteMin_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.deleteMin m === Just m

prop_deleteMax_empty : Property
prop_deleteMax_empty = property1 $ do
  m <- evalMaybe $ mkMap []
  Data.Map.deleteMax m === Just m

export
props : Group
props = MkGroup "Map"
  [ ("prop_eq_refl", prop_eq_refl)
  , ("prop_map_id", prop_map_id)
  , ("prop_from_list", prop_from_list)
  , ("prop_to_list", prop_to_list)
  , ("prop_to_asc_list", prop_to_asc_list)
  , ("prop_to_desc_list", prop_to_desc_list)
  , ("prop_null", prop_null)
  , ("prop_member", prop_member)
  , ("prop_notMember", prop_notMember)
  , ("prop_singleton", prop_singleton)
  , ("prop_insert", prop_insert)
  , ("prop_delete", prop_delete)
  , ("prop_adjust", prop_adjust)
  , ("prop_update", prop_update)
  , ("prop_alterF", prop_alterF)
  , ("prop_alterG", prop_alterG)
  , ("prop_union", prop_union)
  , ("prop_difference", prop_difference)
  , ("prop_intersection", prop_intersection)
  , ("prop_map", prop_map)
  , ("prop_isSubmapOf", prop_isSubmapOf)
  , ("prop_lookupIndex", prop_lookupIndex)
  , ("prop_lookupLT", prop_lookupLT)
  , ("prop_lookupGT", prop_lookupGT)
  , ("prop_lookupLE", prop_lookupLE)
  , ("prop_lookupGE", prop_lookupGE)
  , ("prop_findIndex", prop_findIndex)
  , ("prop_updateAt", prop_updateAt)
  , ("prop_deleteAt", prop_deleteAt)
  , ("prop_findMin", prop_findMin)
  , ("prop_findMax", prop_findMax)
  , ("prop_deleteMin", prop_deleteMin)
  , ("prop_deleteMax", prop_deleteMax)
  , ("prop_deleteFindMin", prop_deleteFindMin)
  , ("prop_deleteFindMax", prop_deleteFindMax)
  , ("prop_updateMin", prop_updateMin)
  , ("prop_updateMax", prop_updateMax)
  , ("prop_updateMinWithKey", prop_updateMinWithKey)
  , ("prop_updateMaxWithKey", prop_updateMaxWithKey)
  , ("prop_minView", prop_minView)
  , ("prop_maxView", prop_maxView)
  , ("prop_minViewWithKey", prop_minViewWithKey)
  , ("prop_maxViewWithKey", prop_maxViewWithKey)
  , ("prop_fromList_empty", prop_fromList_empty)
  , ("prop_find_absent", prop_find_absent)
  , ("prop_findIndex_absent", prop_findIndex_absent)
  , ("prop_elemAt_outOfRange", prop_elemAt_outOfRange)
  , ("prop_updateAt_outOfRange", prop_updateAt_outOfRange)
  , ("prop_deleteAt_outOfRange", prop_deleteAt_outOfRange)
  , ("prop_findMin_empty", prop_findMin_empty)
  , ("prop_findMax_empty", prop_findMax_empty)
  , ("prop_deleteFindMin_empty", prop_deleteFindMin_empty)
  , ("prop_deleteFindMax_empty", prop_deleteFindMax_empty)
  , ("prop_delete_absent", prop_delete_absent)
  , ("prop_deleteMin_empty", prop_deleteMin_empty)
  , ("prop_deleteMax_empty", prop_deleteMax_empty)
  ]
