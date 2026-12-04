```lean
namespace ZeroSingletonTrace

private def lowerMask (n j : ℕ) : BitVec (2 ^ n) :=
  BitVec.ofNat (2 ^ n) ((2 ^ (2 ^ n) - 1) / (2 ^ (2 ^ j) + 1))

private def crossing {n : ℕ} (f : BitVec (2 ^ n)) (j : ℕ) : BitVec (2 ^ n) :=
  let m := lowerMask n j
  f ^^^ (((f &&& m) <<< (2 ^ j : ℕ)) ||| ((f >>> (2 ^ j : ℕ)) &&& m))

private def atLeast {w : ℕ} (a : ℕ → BitVec w) : ℕ → ℕ → BitVec w
  | 0, 0 => ~~~0
  | 0, _ + 1 => 0
  | _ + 1, 0 => ~~~0
  | t + 1, k + 1 => atLeast a t (k + 1) ||| (a t &&& atLeast a t k)

private def legal (n : ℕ) (f : BitVec (2 ^ n)) : Prop :=
  let e := crossing (n := n) f
  let d := fun j => e j &&& ~~~(lowerMask n j)
  let bad₀ := atLeast e n 4 ||| (atLeast e n 3 &&& atLeast d n 1)
  let bad₁ := atLeast e n 5 ||| (atLeast e n 4 &&& atLeast d n 2)
  ((~~~f &&& bad₀) ||| (f &&& bad₁)) = 0

private def originAndSingletons (n : ℕ) : BitVec (2 ^ n) :=
  BitVec.ofNat (2 ^ n)
    ((List.range n).foldl (fun m j => m + 2 ^ (2 ^ j : ℕ)) 1)

-- Expose each closed mask as bit-vector operations before bit-blasting.
private def stripes {w : ℕ} (j : ℕ) : ℕ → BitVec w
  | 0 => ~~~((~~~(0 : BitVec w)) <<< (2 ^ j : ℕ))
  | k + 1 =>
    let m := stripes (w := w) j k
    m ||| (m <<< (2 ^ (j + k + 1) : ℕ))

private def pins {w : ℕ} : ℕ → BitVec w
  | 0 => 1
  | j + 1 => pins (w := w) j ||| ((1 : BitVec w) <<< (2 ^ j : ℕ))

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

private theorem mask10 (j : ℕ) (hj : j < 10) :
    lowerMask 10 j = stripes (w := 1024) j (9 - j) := by
  interval_cases j <;> decide

private theorem mask11 (j : ℕ) (hj : j < 11) :
    lowerMask 11 j = stripes (w := 2048) j (10 - j) := by
  interval_cases j <;> decide

private theorem pins10 : originAndSingletons 10 = pins (w := 1024) 10 := by decide
private theorem pins11 : originAndSingletons 11 = pins (w := 2048) 11 := by decide

theorem no_five_minimal_pairs (f : BitVec 1024)
    (h : legal 10 f) (hz : (f &&& originAndSingletons 10) = 0)
    (a : f.getLsbD 3 = true) (b : f.getLsbD 12 = true)
    (c : f.getLsbD 48 = true) (d : f.getLsbD 192 = true)
    (e : f.getLsbD 768 = true) : False := by
  simp only [legal, atLeast, crossing] at h
  simp (disch := decide) only [mask10, Nat.reduceSub, stripes, Nat.reduceAdd,
    Nat.reducePow] at h
  simp only [pins10, pins, Nat.reducePow] at hz
  bv_decide (config := { timeout := 480 })

theorem no_four_minimal_pairs_and_triple (f : BitVec 2048)
    (h : legal 11 f) (hz : (f &&& originAndSingletons 11) = 0)
    (a : f.getLsbD 3 = true) (b : f.getLsbD 12 = true)
    (c : f.getLsbD 48 = true) (d : f.getLsbD 192 = true)
    (u : f.getLsbD 768 = false) (v : f.getLsbD 1280 = false)
    (w : f.getLsbD 1536 = false) (e : f.getLsbD 1792 = true) : False := by
  simp only [legal, atLeast, crossing] at h
  simp (disch := decide) only [mask11, Nat.reduceSub, stripes, Nat.reduceAdd,
    Nat.reducePow] at h
  simp only [pins11, pins, Nat.reducePow] at hz
  bv_decide (config := { timeout := 600 })

end ZeroSingletonTrace
```
