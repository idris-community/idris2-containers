||| Concurrent regression tests for OrdPSQ1.
module Concurrent.OrdPSQ1

import Data.OrdPSQ
import Data.List
import Data.OrdPSQ1
import Data.Linear.Ref1
import System
import System.Concurrency

%default total

private
iterations : Nat
iterations = 200

private
fill : OrdPSQ1 World region Nat Nat Nat -> Nat -> Nat -> F1 World Bool
fill q offset Z t = True # t
fill q offset (S k) t =
  let ok # t := Data.OrdPSQ1.insert (offset + k) k k q t
   in case ok of
        False => False # t
        True => fill q offset k t

private
insertWorker : OrdPSQ1 World region Nat Nat Nat
            -> Nat -> Ref World Bool -> IO ()
insertWorker q offset flag = do
  ok <- runIO (fill q offset iterations)
  if ok then pure () else runIO (casswap1 flag False)

private
checkInserts : IO Bool
checkInserts = Data.OrdPSQ1.withStoreIO $ \store => do
  q <- runIO (Data.OrdPSQ1.empty store)
  valid <- runIO (ref1 True)
  a <- fork $ insertWorker q 0 valid
  b <- fork $ insertWorker q iterations valid
  c <- fork $ insertWorker q (2 * iterations) valid
  d <- fork $ insertWorker q (3 * iterations) valid
  threadWait a
  threadWait b
  threadWait c
  threadWait d
  ok <- runIO (read1 valid)
  keys <- runIO (Data.OrdPSQ1.keys q)
  let expected = [0..((4 * iterations) `minus` 1)]
  pure (ok && (Data.List.sort <$> keys) == Just expected)

private
move : OrdPSQ1 World region Nat Nat Nat -> OrdPSQ1 World region Nat Nat Nat
    -> Ref World Bool -> Nat -> IO ()
move _ _ _ Z = pure ()
move src dest flag (S k) = do
  result <- runIO (Data.OrdPSQ1.transfer 1 src dest)
  case result of
    Nothing => runIO (casswap1 flag False)
    Just _ => move src dest flag k

private
invariant : OrdPSQ1 World region Nat Nat Nat
         -> OrdPSQ1 World region Nat Nat Nat -> IO Bool
invariant src dest = do
  result <- runIO $ Data.OrdPSQ1.Internal.queryQueues
    (\x, y => case (Data.OrdPSQ.lookup 1 x, Data.OrdPSQ.lookup 1 y) of
      (Just (2, 3), Nothing) => True
      (Nothing, Just (2, 3)) => True
      _ => False) src dest
  pure (result == Just True)

private
watch : OrdPSQ1 World region Nat Nat Nat -> OrdPSQ1 World region Nat Nat Nat
     -> Ref World Bool -> Nat -> IO ()
watch _ _ _ Z = pure ()
watch src dest flag (S k) = do
  ok <- invariant src dest
  if ok then watch src dest flag k else runIO (casswap1 flag False)

private
checkTransfers : IO Bool
checkTransfers = Data.OrdPSQ1.withStoreIO $ \store => do
  src <- runIO (Data.OrdPSQ1.singleton 1 2 3 store)
  dest <- runIO (Data.OrdPSQ1.empty store)
  valid <- runIO (ref1 True)
  observer <- fork $ watch src dest valid (4 * iterations)
  a <- fork $ move src dest valid iterations
  b <- fork $ move dest src valid iterations
  c <- fork $ move src dest valid iterations
  d <- fork $ move dest src valid iterations
  threadWait a
  threadWait b
  threadWait c
  threadWait d
  threadWait observer
  ok <- runIO (read1 valid)
  final <- invariant src dest
  pure (ok && final)

export
main : IO ()
main = do
  inserted <- checkInserts
  moved <- checkTransfers
  when (not (inserted && moved)) $
    assert_total $ idris_crash "Concurrent.OrdPSQ1.main: failed"
