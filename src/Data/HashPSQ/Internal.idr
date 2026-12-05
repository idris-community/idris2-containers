||| Hash Priority Search Queue Internals
module Data.HashPSQ.Internal

import Data.NatPSQ.Internal as NatPSQI
import Data.OrdPSQ          as OrdPSQ
import Data.OrdPSQ.Internal as OrdPSQI

import Data.List
import Data.String
import Derive.Prelude

%default total
%language ElabReflection

--------------------------------------------------------------------------------
--          Bucket
--------------------------------------------------------------------------------

public export
data Bucket : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkBucket :  k
           -> v
           -> OrdPSQI.OrdPSQ k p v
           -> Bucket k p v

%runElab derive "Bucket" [Show]

public export
(Ord k, Eq p, Eq v) => Eq (Bucket k p v) where
  (MkBucket k1 v1 q1) == (MkBucket k2 v2 q2) =
    k1 == k2 &&
    v1 == v2 &&
    q1 == q2

public export
(Ord k, Ord p, Ord v) => Ord (Bucket k p v) where
  compare (MkBucket k1 v1 q1) (MkBucket k2 v2 q2) =
    case compare k1 k2 of
      EQ =>
        case compare v1 v2 of
          EQ  => compare q1 q2
          res => res
      res =>
        res

export
toBucket :  Ord k
         => Ord p
         => OrdPSQI.OrdPSQ k p v
         -> Maybe (p, Bucket k p v)
toBucket opsq =
  case OrdPSQ.minView opsq of
    Just (k, p, x, opsq') =>
      Just (p, MkBucket k x opsq')
    Nothing               =>
      Nothing

||| Smart constructor which takes care of placing the minimum element directly
||| in the Bucket.
||| Returns Nothing if insertion or bucket construction fails.
export
mkBucket :  Ord k
         => Ord p
         => k
         -> p
         -> v
         -> OrdPSQI.OrdPSQ k p v
         -> Maybe (p, Bucket k p v)
mkBucket k p x opsq = do
  opsq' <- OrdPSQ.insert k p x opsq
  toBucket opsq'

--------------------------------------------------------------------------------
--          HashPSQ
--------------------------------------------------------------------------------

||| A priority search queue with keys of type k and priorities of type p
||| and values of type v.
||| A HashPSQ offers very similar performance to NatPSQ.
||| In case of collisions, it uses an OrdPSQ locally to solve those.
||| This means worst case complexity is usually given by O(min(n,W), log n), where W is the number of bits in an Int.
||| This simplifies to O(min(n, W)) since log n is always smaller than W on current machines.
public export
data HashPSQ : (k : Type) -> (p : Type) -> (v : Type) -> Type where
  MkHashPSQ :  NatPSQI.NatPSQ p (Bucket k p v)
            -> HashPSQ k p v

%runElab derive "HashPSQ" [Show]

public export
(Ord k, Eq p, Eq v) => Eq (HashPSQ k p v) where
  (MkHashPSQ q1) == (MkHashPSQ q2) =
    q1 == q2

public export
(Ord k, Ord p, Ord v) => Ord (HashPSQ k p v) where
  compare (MkHashPSQ q1) (MkHashPSQ q2) =
    compare q1 q2
