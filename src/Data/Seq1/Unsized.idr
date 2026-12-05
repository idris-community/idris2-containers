||| General purpose linear two-end finite sequences.
|||
||| This is implemented by finger tree.
module Data.Seq1.Unsized

import Control.WellFounded
import Data.Linear.Ref1
import public Data.Zippable

import Data.Seq.Internal

%default total

||| A linear two-end finite sequence.
export
data Seq1 : (s : Type) -> (e : Type) -> Type where
  MkSeq1 : Ref s (FingerTree (Elem e))
        -> Seq1 s e

||| O(1). The empty sequence.
export
empty : F1 s (Seq1 s e)
empty t =
  let tr # t := ref1 Empty t
    in MkSeq1 tr # t

||| O(1). A singleton sequence.
export
singleton :  e
          -> F1 s (Seq1 s e)
singleton a t =
  let tr # t := ref1 (Single (MkElem a)) t
    in MkSeq1 tr # t

||| O(n). A sequence of length n with a the value of every element.
export
replicate :  (n : Nat)
          -> (a : e)
          -> F1 s (Seq1 s e)
replicate n a t =
  let tr # t := ref1 (replicate' n a) t
    in MkSeq1 tr # t

||| O(1). The number of elements in the sequence.
export
length :  Seq1 s a
       -> F1 s Nat
length (MkSeq1 tr) t =
  let tr' # t := read1 tr t
    in length' tr' # t

||| O(n). Reverse the sequence.
export
reverse :  Seq1 s a
        -> F1' s
reverse (MkSeq1 tr) t =
  casmod1 tr (\tr' => reverseTree id tr') t

export infixr 5 `cons`
||| O(1). Add an element to the left end of a sequence.
export
cons :  e
     -> Seq1 s e
     -> F1' s
(a `cons` (MkSeq1 tr)) t =
  casmod1 tr (\tr' => MkElem a `consTree` tr') t

export infixl 5 `snoc`
||| O(1). Add an element to the right end of a sequence.
export
snoc :  Seq1 s e
     -> e
     -> F1' s
((MkSeq1 tr) `snoc` a) t =
  casmod1 tr (\tr' => tr' `snocTree` MkElem a) t

||| O(1). View from the left of the sequence.
export
viewl :  Seq1 s e
      -> F1 s (Maybe (e, Seq1 s e))
viewl (MkSeq1 tr) t =
  casupdate1 tr
    (\tr' =>
      case viewLTree tr' of
        Just (MkElem a, tr'') =>
          (tr'', Just (a, MkSeq1 tr))
        Nothing               =>
          (tr', Nothing)
    ) t

||| O(1). The first element of the sequence.
export
head :  Seq1 s e
     -> F1 s (Maybe e)
head (MkSeq1 tr) t =
  let tr' # t := read1 tr t
   in case viewLTree tr' of
        Just (MkElem a, _) =>
          Just a # t
        Nothing            =>
          Nothing # t

||| O(1). The elements after the head of the sequence.
||| Returns an empty sequence when the sequence is empty.
export
tail :  Seq1 s e
     -> F1' s
tail (MkSeq1 tr) t =
  casmod1 tr
    (\tr' =>
      case viewLTree tr' of
        Just (MkElem _, tr'') =>
          tr''
        Nothing               =>
          tr'
    ) t

||| O(1). View from the right of the sequence.
export
viewr :  Seq1 s e
      -> F1 s (Maybe (Seq1 s e, e))
viewr (MkSeq1 tr) t =
  casupdate1 tr
    (\tr' =>
      case viewRTree tr' of
        Just (tr'', MkElem a) =>
          (tr'', Just (MkSeq1 tr, a))
        Nothing               =>
          (tr', Nothing)
    ) t

||| O(1). The elements before the last element of the sequence.
||| Returns an empty sequence when the sequence is empty.
export
init :  Seq1 s e
     -> F1' s
init (MkSeq1 tr) t =
  casmod1 tr
    (\tr' =>
      case viewRTree tr' of
        Just (tr'', MkElem _) =>
          tr''
        Nothing               =>
          tr'
    ) t

||| O(1). The last element of the sequence.
export
last :  Seq1 s e
     -> F1 s (Maybe e)
last (MkSeq1 tr) t =
  let tr' # t := read1 tr t
    in case viewRTree tr' of
         Just (_, MkElem a) =>
           Just a # t
         Nothing            =>
           Nothing # t

||| O(n). Turn a list into a sequence.
export
fromList :  List e
         -> F1 s (Seq1 s e)
fromList xs t =
  let tr # t := ref1 (foldr (\x, acc => MkElem x `consTree` acc) Empty xs) t
    in (MkSeq1 tr) # t

||| Turn a sequence into a list. O(n)
export
toList :  Seq1 s e
       -> F1 s (List e)
toList seq t =
  go seq Lin t
  where
    go :  Seq1 s e
       -> (sl : SnocList e)
       -> F1 s (List e)
    go seq sl t =
      let tr # t := Data.Seq1.Unsized.viewl seq t
        in case tr of
             Nothing       =>
               (sl <>> []) # t
             Just (x, tr') =>
               (assert_total (go tr' (sl :< x))) t

||| The element at the specified position. O(log(min(i, n-i)))
||| Returns Nothing if the index is out of range or lookup fails.
export
index :  Nat
      -> Seq1 s e
      -> F1 s (Maybe e)
index i (MkSeq1 tr) t =
  let tr' # t := read1 tr t
    in case i < length' tr' of
         True =>
           case lookupTree i tr' of
             Just (_, MkElem a) =>
               Just a # t
             Nothing =>
               Nothing # t
         False =>
           Nothing # t

||| Update the element at the specified position.
||| Returns False if the index is out of range or adjustment fails.
||| On failure, the original sequence remains unchanged.
||| The operation is atomic. O(log(min(i, n-i)))
export
adjust :  (e -> e)
       -> Nat
       -> Seq1 s e
       -> F1 s Bool
adjust f i (MkSeq1 tr) t =
  casupdate1 tr
    (\tr' =>
      case i < length' tr' of
        True =>
          case adjustTree (const (map f)) i tr' of
            Just tr'' =>
              (tr'', True)
            Nothing =>
              (tr', False)
        False =>
          (tr', False)
    ) t

||| Replace the element at the specified position.
||| Returns False if the index is out of range or replacement fails.
||| On failure, the original sequence remains unchanged.
||| The operation is atomic. O(log(min(i, n-i)))
export
update :  Nat
       -> e
       -> Seq1 s e
       -> F1 s Bool
update i a seq t =
  adjust (const a) i seq t

||| Dump the internal structure of the finger tree.
export
show' :  Show e
      => Seq1 s e
      -> F1 s String
show' (MkSeq1 tr) t =
  let tr' # t := read1 tr t
    in showPrec Open tr' # t
