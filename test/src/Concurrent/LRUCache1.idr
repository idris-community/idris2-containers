module Concurrent.LRUCache1

import Data.Hashable
import Data.LRUCache1
import Data.Linear.Ref1
import Data.Vect as V
import System
import System.Concurrency

%default total

private
ITER  : Nat
ITER  = 1000

private
DELAY : Nat
DELAY = 100

private
inc :  LRUCache1 s Nat Nat
    -> Nat
    -> F1 s Bool
inc c 0 t =
  let result # t := Data.LRUCache1.insert 0 0 c t
    in case result of
         Nothing =>
           False # t
         Just _ =>
           True # t
inc c (S k) t =
  let result # t := Data.LRUCache1.insert (S k) (S k) c t
    in case result of
         Nothing =>
           False # t
         Just c' =>
           inc c' k t

private
runIterations :  LRUCache1 s Nat Nat
              -> Nat
              -> F1 s Bool
runIterations c 0 t =
  True # t
runIterations c (S k) t =
  let success # t := inc c DELAY t
    in case success of
         False =>
           False # t
         True =>
           runIterations c k t

prog : LRUCache1 World Nat Nat -> IO ()
prog c = do
  success <- runIO (runIterations c ITER)
  case success of
    True =>
      pure ()
    False =>
      putStrLn "Concurrent.LRUCache1: insertion failed"

private
runProg : Nat -> IO (List (Nat, Nat))
runProg n = do
  c  <- runIO (empty 1_000_000_000)
  ts <- sequence $ V.replicate n (fork $ prog c)
  traverse_ (\t => threadWait t) ts
  runIO (toList c)

export
main : IO ()
main = do
  us <- runProg 4
  when (length us /= 101) $
    assert_total $ idris_crash "Concurrent.LRUCache1.main: leaky LRUCache1"
