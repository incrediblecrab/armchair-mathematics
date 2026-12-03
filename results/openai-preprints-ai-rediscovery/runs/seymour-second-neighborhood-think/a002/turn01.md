```lean
namespace SixCheapColumn

abbrev W := BitVec 8

def allSix (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

def sumSix (f : ℕ → W) : W :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def unionSix (f : ℕ → W) : W :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5

def sortedSix (f : ℕ → W) : Bool :=
  decide (f 0 ≤ f 1) && decide (f 1 ≤ f 2) && decide (f 2 ≤ f 3) &&
  decide (f 3 ≤ f 4) && decide (f 4 ≤ f 5)

def bitAt (x : W) (i : ℕ) : W := (x >>> i) &&& 1

def pop (x : W) : W :=
  let u := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let v := (u &&& 0x33) + ((u >>> 2) &&& 0x33)
  (v &&& 0x0f) + (v >>> 4)

def cover (D : ℕ → W) (l : W) : W :=
  l ||| unionSix (fun j => D j &&& (-(bitAt l j)))

-- For z missing B-neighbors, this is
-- (5-z) * h + 3*z*(5-z)/2 ≤ w + 2*(5-z)*s.
def rowBudget (s z h w : W) : Bool :=
  ((z != 0) || decide (5*h ≤ w + 10*s)) &&
  ((z != 1) || decide (4*h + 6 ≤ w + 8*s)) &&
  ((z != 2) || decide (3*h + 9 ≤ w + 6*s)) &&
  ((z != 3) || decide (2*h + 9 ≤ w + 4*s)) &&
  ((z != 4) || decide (h + 6 ≤ w + 2*s))

-- Only one B-column is needed. Its parent mask is p; its cost is its
-- outdegree inside B plus the number of missing A-parents. The sum of
-- the five costs is at most 10 + Σ m, so some column costs at most q,
-- where q = floor ((10 + Σ m) / 5).
def possible (rows missing : ℕ → W) (parents q : W) : Bool :=
  let D := fun i => rows i &&& 63
  let m := fun i => missing i &&& 7
  let p := parents &&& 63
  let s := fun i => pop (D i)
  let full := unionSix (fun j => (((m j - 1) >>> 7) <<< j))
  let key := fun i => 16 * m i + 2 * s i + bitAt p i
  sortedSix key &&
  decide (sumSix s ≤ 15) && decide (sumSix m ≤ 9) &&
  ((q == 2) || (q == 3)) && decide (5*q ≤ 10 + sumSix m) &&
  decide (6 ≤ pop p + q) &&
  allSix (fun i =>
    let di := D i
    let z := m i
    let k := s i
    let h := cover D di
    let hf := h &&& full
    let w := sumSix (fun j => m j &&& (-(bitAt h j)))
    decide (z < k) && decide (z ≤ 4) &&
    rowBudget k z (pop h) w &&
    decide (pop hf < 2*k) &&
    allSix (fun j =>
      let remaining := di &&& ~~~((1 : W) <<< j)
      let lost := hf &&& ~~~(cover D remaining)
      ((bitAt di j &&& bitAt (D j) i) == 0) &&
      ((lost &&& (lost - 1)) == 0) &&
      -- If i points to b, its ball contains H_i and the B-neighbors
      -- of each j in {i} ∪ D_i. At least |H_i ∩ p| of the former
      -- cannot be successors of b. Using d⁺(b) ≥ 6 and badness at i
      -- gives the bound below after subtracting |H_i ∩ p| from |p|.
      ((bitAt p i == 0) ||
       (bitAt (di ||| ((1 : W) <<< i)) j == 0) ||
       decide (8 + 2*z ≤ 2*k + q + m j + pop (p &&& ~~~h)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_sorted_six_five_cheap_column
    (rows missing : ℕ → W) (parents q : W) :
    possible rows missing parents q = false := by
  dsimp only [possible, sortedSix, allSix, sumSix, cover, unionSix,
    rowBudget, bitAt, pop]
  bv_decide (config := { timeout := 1200 })

end SixCheapColumn
```
