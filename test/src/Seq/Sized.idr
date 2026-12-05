module Seq.Sized

import Hedgehog
import Data.List
import Data.Seq.Sized
import Data.Vect

%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)

seqOf : (xs : List a) -> Gen (Seq (length xs) a)
seqOf xs = pure $ fromList xs

seqBits : (xs : List Bits8) -> Gen (Seq (length xs) Bits8)
seqBits xs = pure $ fromList xs

prop_eq_refl : Property
prop_eq_refl = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  vs === map id vs

prop_from_to_list : Property
prop_from_to_list = property $ do
  vs <- forAll (list (linear 0 10) anyBits8)
  Data.Seq.Sized.toVect (Data.Seq.Sized.fromList vs)
    === Just (Data.Vect.fromList vs)

prop_null : Property
prop_null = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  null vs === null (toList vs)

prop_size : Property
prop_size = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  length vs === length (toList vs)

prop_replicate : Property
prop_replicate = property $ do
  n <- forAll (nat (linear 0 20))
  v <- forAll anyBits8
  Data.Seq.Sized.toVect (Data.Seq.Sized.replicate n v)
    === Just (Data.Vect.replicate n v)

prop_take : Property
prop_take = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  vs' <- evalMaybe $ Data.Seq.Sized.take Z vs
  toList vs' === Data.List.take Z (toList vs)

prop_drop : Property
prop_drop = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  vs' <- evalMaybe $ Data.Seq.Sized.drop Z vs
  toList vs' === Data.List.drop Z (toList vs)

prop_cons : Property
prop_cons = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  let vs' = cons 1 vs
  (1 :: (toList vs)) === toList vs'

prop_snoc : Property
prop_snoc = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll $ seqBits xs
  let vs' = snoc vs 1
  snoc (toList vs) 1 === toList vs'

prop_concat : Property
prop_concat = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  ys <- forAll (list (linear 0 20) anyBits8)
  x <- forAll $ seqBits xs
  y <- forAll $ seqBits ys
  let xsys = (++) x y
  (toList x) ++ (toList y) === toList xsys

prop_from_to_vect : Property
prop_from_to_vect = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  let vs = Data.Vect.fromList xs
  Data.Seq.Sized.toVect (Data.Seq.Sized.fromVect vs)
    === Just vs

prop_toVect_empty : Property
prop_toVect_empty = property1 $
  Data.Seq.Sized.toVect
    (the (Seq 0 Bits8) Data.Seq.Sized.empty)
      === Just []

prop_viewl : Property
prop_viewl = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  (v, rest) <- evalMaybe $ Data.Seq.Sized.viewl xs
  v === the Integer 1
  toList rest === [2, 3]

prop_viewr : Property
prop_viewr = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  (rest, v) <- evalMaybe $ Data.Seq.Sized.viewr xs
  v === the Integer 3
  toList rest === [1, 2]

prop_index : Property
prop_index = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  Data.Seq.Sized.index 0 xs === Just (the Integer 1)
  Data.Seq.Sized.index 1 xs === Just 2
  Data.Seq.Sized.index 2 xs === Just 3

prop_index' : Property
prop_index' = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  Data.Seq.Sized.index' xs FZ === Just (the Integer 1)
  Data.Seq.Sized.index' xs (FS FZ) === Just 2
  Data.Seq.Sized.index' xs (FS (FS FZ)) === Just 3

prop_adjust : Property
prop_adjust = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  ys <- evalMaybe $ Data.Seq.Sized.adjust (+ 4) 1 xs
  toList ys === the (List Integer) [1, 6, 3]

prop_update : Property
prop_update = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3]
  ys <- evalMaybe $ Data.Seq.Sized.update 1 4 xs
  toList ys === the (List Integer) [1, 4, 3]

prop_splitAt : Property
prop_splitAt = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3, 4]
  (l, r) <- evalMaybe $ Data.Seq.Sized.splitAt 2 xs
  toList l === the (List Integer) [1, 2]
  toList r === [3, 4]
  actual   <- evalMaybe $ Data.Seq.Sized.toVect (l ++ r)
  expected <- evalMaybe $ Data.Seq.Sized.toVect xs
  actual === expected

prop_take_nonzero : Property
prop_take_nonzero = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3, 4]
  ys <- evalMaybe $ Data.Seq.Sized.take 2 xs
  toList ys === the (List Integer) [1, 2]

prop_drop_nonzero : Property
prop_drop_nonzero = property1 $ do
  let xs = Data.Seq.Sized.fromVect [1, 2, 3, 4]
  ys <- evalMaybe $ Data.Seq.Sized.drop 2 xs
  toList ys === the (List Integer) [3, 4]

export
props : Group
props = MkGroup "Seq (Sized)"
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
  , ("prop_from_to_vect", prop_from_to_vect)
  , ("prop_toVect_empty", prop_toVect_empty)
  , ("prop_viewl", prop_viewl)
  , ("prop_viewr", prop_viewr)
  , ("prop_index", prop_index)
  , ("prop_index'", prop_index')
  , ("prop_adjust", prop_adjust)
  , ("prop_update", prop_update)
  , ("prop_splitAt", prop_splitAt)
  , ("prop_take_nonzero", prop_take_nonzero)
  , ("prop_drop_nonzero", prop_drop_nonzero)
  ]
