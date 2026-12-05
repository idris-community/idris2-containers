module Seq.Unsized

import Hedgehog
import Data.List
import Data.Seq.Unsized

%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)

seqOf : Gen a -> Gen (Seq a)
seqOf g = fromList <$> list (linear 0 20) g

seqOf' : Gen a -> Gen (Seq a)
seqOf' g = fromList <$> list (linear 1 20) g

seqBits : Gen (Seq Bits8)
seqBits = seqOf anyBits8

seqBits' : Gen (Seq Bits8)
seqBits' = seqOf' anyBits8

prop_eq_refl : Property
prop_eq_refl = property $ do
  vs <- forAll seqBits
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  vs <- forAll seqBits
  vs === map id vs

prop_from_to_list : Property
prop_from_to_list = property $ do
  vs <- forAll (list (linear 0 10) anyBits8)
  toList (fromList vs) === vs

prop_null : Property
prop_null = property $ do
  vs <- forAll seqBits
  null vs === null (toList vs)

prop_size : Property
prop_size = property $ do
  vs <- forAll seqBits
  length vs === length (toList vs)

prop_replicate : Property
prop_replicate = property $ do
  vs <- forAll seqBits
  toList (Data.Seq.Unsized.replicate 5 1) === replicate 5 1

prop_take : Property
prop_take = property $ do
  vs <- forAll seqBits
  vs' <- evalMaybe $ Data.Seq.Unsized.take 1 vs
  toList vs' === Data.List.take 1 (toList vs)

prop_drop : Property
prop_drop = property $ do
  vs <- forAll seqBits
  let n = length vs `minus` 1
  vs' <- evalMaybe $ Data.Seq.Unsized.drop n vs
  toList vs' === Data.List.drop n (toList vs)

prop_cons : Property
prop_cons = property $ do
  vs <- forAll seqBits
  (1 :: (toList vs)) === toList (1 `cons` vs)

prop_snoc : Property
prop_snoc = property $ do
  vs <- forAll seqBits
  (toList vs) ++ [1] === toList (vs `snoc` 1)

prop_concat : Property
prop_concat = property $ do
  x <- forAll seqBits
  y <- forAll seqBits
  (toList x) ++ (toList y) === toList ((++) x y)

prop_index_fix : Property
prop_index_fix = property1 $ do
  let vs  = fromList [1 .. 15]
      vs' = for [0 .. ((length vs) `minus` 1)] $ \i => index i vs
  case vs' of
    Nothing =>
      failure
    Just vs' =>
      vs' === [ 1
              , 2
              , 3
              , 4
              , 5
              , 6
              , 7
              , 8
              , 9
              , 10
              , 11
              , 12
              , 13
              , 14
              , 15
              ]

prop_concat_fix : Property
prop_concat_fix = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1 .. 18])
           ++ Data.Seq.Unsized.fromList [19, 20]
  l <- evalMaybe $ Data.Seq.Unsized.take 19 vs
  r <- evalMaybe $ Data.Seq.Unsized.drop 19 vs
  (length vs, toList l, toList r) ===
    (20, [1 .. 19], [20])

prop_index : Property
prop_index = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  Data.Seq.Unsized.index 0 vs === Just 1
  Data.Seq.Unsized.index 1 vs === Just 2
  Data.Seq.Unsized.index 2 vs === Just 3

prop_index_outOfRange : Property
prop_index_outOfRange = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  Data.Seq.Unsized.index 3 vs === Nothing
  Data.Seq.Unsized.index 100 vs === Nothing

prop_index_empty : Property
prop_index_empty = property1 $
  Data.Seq.Unsized.index 0
    (the (Seq Integer) Data.Seq.Unsized.empty) === Nothing

prop_adjust : Property
prop_adjust = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  vs' <- evalMaybe $ Data.Seq.Unsized.adjust (+ 4) 1 vs
  toList vs' === [1, 6, 3]

prop_update : Property
prop_update = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  vs' <- evalMaybe $ Data.Seq.Unsized.update 1 4 vs
  toList vs' === [1, 4, 3]

prop_adjust_outOfRange : Property
prop_adjust_outOfRange = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  Data.Seq.Unsized.adjust (+ 4) 3 vs === Just vs

prop_update_outOfRange : Property
prop_update_outOfRange = property1 $ do
  let vs = Data.Seq.Unsized.fromList
             (the (List Integer) [1, 2, 3])
  Data.Seq.Unsized.update 3 4 vs === Just vs

prop_splitAt : Property
prop_splitAt = property $ do
  vs <- forAll seqBits
  i  <- forAll (nat (linear 0 (length vs)))
  (l, r) <- evalMaybe $ Data.Seq.Unsized.splitAt i vs
  toList l === Data.List.take i (toList vs)
  toList r === Data.List.drop i (toList vs)
  toList (l ++ r) === toList vs
  length l + length r === length vs

prop_splitAt_outOfRange : Property
prop_splitAt_outOfRange = property $ do
  vs <- forAll seqBits
  (l, r) <- evalMaybe $
    Data.Seq.Unsized.splitAt (S (length vs)) vs
  toList l === toList vs
  toList r === []

prop_splitAt_empty : Property
prop_splitAt_empty = property1 $ do
  let vs = the (Seq Integer) Data.Seq.Unsized.empty
  (l, r) <- evalMaybe $ Data.Seq.Unsized.splitAt 0 vs
  toList l === []
  toList r === []

prop_index_adjust : Property
prop_index_adjust = property $ do
  xs <- forAll (list (linear 1 100) anyBits8)
  i  <- forAll (nat (linear 0 (length xs `minus` 1)))
  let vs = Data.Seq.Unsized.fromList xs
  v <- evalMaybe $ Data.Seq.Unsized.index i vs
  vs' <- evalMaybe $ Data.Seq.Unsized.adjust (+ 1) i vs
  Data.Seq.Unsized.index i vs' === Just (v + 1)
  length vs' === length vs

export
props : Group
props = MkGroup "Seq (Unsized)"
  [ ("prop_eq_refl", prop_eq_refl)
  , ("prop_map_id", prop_map_id)
  , ("prop_from_to_list", prop_from_to_list)
  , ("prop_null", prop_null)
  , ("prop_size", prop_size)
  , ("prop_replicate", prop_replicate)
  , ("prop_take", prop_take)
  , ("prop_drop", prop_drop)
  , ("prop_cons", prop_cons)
  , ("prop_snoc", prop_snoc)
  , ("prop_concat", prop_concat)
  , ("prop_index_fix", prop_index_fix)
  , ("prop_concat_fix", prop_concat_fix)
  , ("prop_index", prop_index)
  , ("prop_index_outOfRange", prop_index_outOfRange)
  , ("prop_index_empty", prop_index_empty)
  , ("prop_adjust", prop_adjust)
  , ("prop_update", prop_update)
  , ("prop_adjust_outOfRange", prop_adjust_outOfRange)
  , ("prop_update_outOfRange", prop_update_outOfRange)
  , ("prop_splitAt", prop_splitAt)
  , ("prop_splitAt_outOfRange", prop_splitAt_outOfRange)
  , ("prop_splitAt_empty", prop_splitAt_empty)
  , ("prop_index_adjust", prop_index_adjust)
  ]
