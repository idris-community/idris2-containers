module Main

import BoundedQueue.Unsized
import BoundedQueue1.Unsized
import Concurrent.BoundedQueue1
import Concurrent.HashPSQ1
import Concurrent.LRUCache1
import Concurrent.Map1
import Concurrent.NatPSQ1
import Concurrent.OrdPSQ1
import Concurrent.Seq1
import Concurrent.Set1
import HashPSQ
import HashPSQ1
import Hedgehog
import LRUCache
import LRUCache1
import Map
import Map1
import NatPSQ
import NatPSQ1
import OrdPSQ
import OrdPSQ1
import Seq.Sized
import Seq.Unsized
import Seq1.Unsized
import Set
import Set1

%default total

main : IO ()
main = do
  Concurrent.BoundedQueue1.main
  Concurrent.HashPSQ1.main
  Concurrent.LRUCache1.main
  Concurrent.Map1.main
  Concurrent.NatPSQ1.main
  Concurrent.OrdPSQ1.main
  Concurrent.Seq1.main
  Concurrent.Set1.main
  test
    [ BoundedQueue.Unsized.props
    , BoundedQueue1.Unsized.props
    , HashPSQ.props
    , HashPSQ1.props
    , LRUCache.props
    , LRUCache1.props
    , Map.props
    , Map1.props
    , NatPSQ.props
    , NatPSQ1.props
    , OrdPSQ.props
    , OrdPSQ1.props
    , Seq.Sized.props
    , Seq.Unsized.props
    , Seq1.Unsized.props
    , Set.props
    , Set1.props
    ]
