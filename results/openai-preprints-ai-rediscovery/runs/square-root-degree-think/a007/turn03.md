```lean
namespace DisjointPairCut

abbrev H := Fin 3
abbrev X := Cube (Fin 4)
abbrev Y := Cube (Fin 5)
abbrev Slice := Cube H → Bool

def spin (b : Bool) : ℤ := if b then -1 else 1

def cubic (v : Slice) : ℤ :=
  ∑ t : Cube H, spin (v t) * ∏ j, spin (t j)

def link (v : Slice) (j : H) : ℤ :=
  (∑ t : Cube H, spin (v t) * ∏ i ∈ Finset.univ.erase j, spin (t i)) / 4

def score (w : ℤ) (v : Slice) : ℤ :=
  3 * (∑ t : Cube H, spin (v t) * ∑ j, spin (t j)) +
  2 * w * ∑ t : Cube H, spin (v t)

def off (a b w : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then max 3 (2 * abs w)
  else if a*b = 0 then max (3-w*(a+b)) (w*(a+b))
  else if a+b = 0 then 3 else 0

def onVal (a b w : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then 3 + abs w
  else if a*b = 0 then 3 else abs w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem heavy_cut : ∀ v : Slice, cubic v = 0 →
    -1 ≤ link v 0 → link v 0 ≤ 1 → -1 ≤ link v 1 → link v 1 ≤ 1 →
    ∀ k : Fin 19, let w := (k.val : ℤ)-9
      score w v ≤ 8 * (if link v 2 = 0 then off (link v 0) (link v 1) w
                         else onVal (link v 0) (link v 1) w) := by
  decide +kernel

def firstPair (x : X) : ℤ := (spin (x 0) + spin (x 1)) / 2
def secondPair (x : X) : ℤ := (spin (x 2) + spin (x 3)) / 2

def weight (a x : X) (y : Y) : ℤ :=
  (∑ i, spin (a i) * spin (x i)) + ∑ i, spin (y i)

private theorem pair_range : ∀ x : X,
    -1 ≤ firstPair x ∧ firstPair x ≤ 1 ∧
    -1 ≤ secondPair x ∧ secondPair x ≤ 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem weight_range : ∀ (a x : X) (y : Y),
    -9 ≤ weight a x y ∧ weight a x y ≤ 9 := by decide +kernel

/-- An affine integer profile is either identically zero or has at most
sixteen zeros on the five remaining light inputs. -/
private theorem half_cut (g : Y → ℤ) (c : ℤ) (b : Fin 5 → ℤ)
    (hg : ∀ y, g y = c + ∑ i, if y i then b i else 0) :
    (∀ y, g y = 0) ∨ (∑ y : Y, if g y = 0 then (1 : ℤ) else 0) ≤ 16 := by
  classical
  by_cases hb : ∃ j, b j ≠ 0
  · obtain ⟨j, hj⟩ := hb
    let flip (y : Y) : Y := fun i => if i = j then !(y i) else y i
    have invol (y : Y) : flip (flip y) = y := by
      funext i
      by_cases hi : i = j <;> simp [flip, hi]
    let e : Y ≃ Y := ⟨flip, flip, invol, invol⟩
    have different (y : Y) : g (e y) ≠ g y := by
      have diff : g (e y) - g y =
          (if !(y j) then b j else 0) - (if y j then b j else 0) := by
        rw [hg (e y), hg y]
        simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp [e, flip]
        · intro i _ hi
          simp [e, flip, hi]
        · simp
      intro he
      rw [he, sub_self] at diff
      cases h : y j <;> simp [h] at diff <;> omega
    let z (y : Y) : ℤ := if g y = 0 then 1 else 0
    have one (y : Y) : z y + z (e y) ≤ 1 := by
      have hd := different y
      dsimp only [z]
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => one y)
    rw [Finset.sum_add_distrib, e.sum_comp z] at hsum
    have size : (∑ _y : Y, (1 : ℤ)) = 32 := by decide +kernel
    rw [size] at hsum
    right
    change (∑ y, z y) ≤ 16
    omega
  · have hb' (i : Fin 5) : b i = 0 := by
      by_contra hn
      exact hb ⟨i, hn⟩
    have eq (y : Y) : g y = c := by simp [hg y, hb']
    by_cases hc : c = 0
    · exact Or.inl (fun y => (eq y).trans hc)
    · right
      simp [eq, hc]

def low (a x : X) (y : Y) : ℤ :=
  off (firstPair x) (secondPair x) (weight a x y)

def highVal (a x : X) (y : Y) : ℤ :=
  onVal (firstPair x) (secondPair x) (weight a x y)

def price (x : X) : ℤ :=
  if firstPair x = 0 ∧ secondPair x = 0 then 0
  else if firstPair x * secondPair x = 0 then 1
  else if firstPair x + secondPair x = 0 then 2 else 0

def rowCap (a x : X) : ℤ :=
  max (∑ y, low a x y)
    (min (∑ y, max (low a x y) (highVal a x y))
      ((∑ y, max (low a x y - price x) (highVal a x y)) + price x * 16))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total_cap : ∀ a : X, (∑ x, rowCap a x) ≤ 2400 := by
  decide +kernel

/-- For three heavy and nine light inputs, two disjoint genuine two-bit
heavy-pair links already exclude a win. The third link can overlap either
of them, involve fresh bits, vanish, or attain a pole. Its only restriction
here is affinity on the five spare bits at each pinning of the first four.
The raw score has denominator 4096, so the bound is 75/16 < sqrt 22. -/
theorem two_disjoint_pairs (a : X) (f : X → Y → Slice)
    (hH : ∀ x y, cubic (f x y) = 0)
    (h₀ : ∀ x y, link (f x y) 0 = firstPair x)
    (h₁ : ∀ x y, link (f x y) 1 = secondPair x)
    (h₂ : ∀ x, ∃ (c : ℤ) (b : Fin 5 → ℤ), ∀ y,
      link (f x y) 2 = c + ∑ i, if y i then b i else 0) :
    (∑ x, ∑ y, score (weight a x y) (f x y)) ≤ 19200 := by
  classical
  have rowBound (x : X) : (∑ y, score (weight a x y) (f x y)) ≤
      8 * rowCap a x := by
    let g (y : Y) := link (f x y) 2
    let z (y : Y) : ℤ := if g y = 0 then 1 else 0
    let R (y : Y) := if g y = 0 then low a x y else highVal a x y
    have point (y : Y) : score (weight a x y) (f x y) ≤ 8 * R y := by
      obtain ⟨hw₀,hw₁⟩ := weight_range a x y
      let k : Fin 19 := ⟨(weight a x y + 9).toNat, by omega⟩
      have hk : (k.val : ℤ)-9 = weight a x y := by dsimp [k]; omega
      obtain ⟨p,q,r,s⟩ := pair_range x
      have h := heavy_cut (f x y) (hH x y)
        (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₁]) (by rwa [h₁]) k
      simpa only [hk, h₀, h₁, R, g, low, highVal] using h
    have sumPoint := Finset.sum_le_sum (s := Finset.univ) (fun y _ => point y)
    rw [← Finset.mul_sum] at sumPoint
    apply sumPoint.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    obtain ⟨c,b,form⟩ := h₂ x
    rcases half_cut g c b form with empty | few
    · have eq (y : Y) : R y = low a x y := if_pos (empty y)
      simp only [eq]
      exact le_max_left _ _
    · change (∑ y, z y) ≤ 16 at few
      apply le_trans _ (le_max_right _ _)
      apply le_min
      · apply Finset.sum_le_sum
        intro y _
        dsimp only [R]
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      · have per (y : Y) : R y ≤ max (low a x y - price x) (highVal a x y) +
            price x * z y := by
          by_cases h : g y = 0
          · simp only [R, z, if_pos h, mul_one]
            linarith only [le_max_left (low a x y - price x) (highVal a x y)]
          · simp only [R, z, if_neg h, mul_zero, add_zero]
            exact le_max_right _ _
        have charge := Finset.sum_le_sum (s := Finset.univ) (fun y _ => per y)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at charge
        have hp : 0 ≤ price x := by unfold price; split_ifs <;> decide
        exact charge.trans (add_le_add_left (mul_le_mul_of_nonneg_left few hp) _)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => rowBound x)
  rw [← Finset.mul_sum] at total
  have h := total_cap a
  omega

end DisjointPairCut
```
