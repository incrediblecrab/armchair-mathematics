```lean
namespace ParityAlias

def xorMask {ι : Type*} [DecidableEq ι] (s t : Finset ι) : Finset ι :=
  (s \ t) ∪ (t \ s)

private theorem sign_mul_self' (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem char_square {ι : Type*} (s : Finset ι) (x : Cube ι) :
    character s x * character s x = 1 := by
  classical
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sign_mul_self' (x i)

private theorem char_union' {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (x : Cube ι) (hd : Disjoint s t) :
    character (s ∪ t) x = character s x * character t x := by
  unfold character
  rw [Finset.prod_union hd]

theorem char_xorMask {ι : Type*} [DecidableEq ι] (s t : Finset ι) (x : Cube ι) :
    character (xorMask s t) x = character s x * character t x := by
  have ds : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2
  have dt : Disjoint (t \ s) (s ∩ t) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').1
  have dst : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  have es : (s \ t) ∪ (s ∩ t) = s := by
    ext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  have et : (t \ s) ∪ (s ∩ t) = t := by
    ext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  have hs := char_union' x ds
  have ht := char_union' x dt
  rw [es] at hs
  rw [et] at ht
  rw [xorMask, char_union' x dst, hs, ht]
  linear_combination -(character (s \ t) x * character (t \ s) x) *
    (char_square (s ∩ t) x)

-- Walsh transform in the two extra votes only.
noncomputable def part {ι : Type*} (F : Cube ι → Bool → Bool → ℝ)
    (u v : Bool) (x : Cube ι) : ℝ :=
  (F x false false + sign u * F x true false + sign v * F x false true +
    sign u * sign v * F x true true) / 4

theorem coeff_two_checks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Cube ι → Bool → Bool → ℝ) (A B S : Finset ι)
    (U V : Cube ι → Bool) (e h : ℝ)
    (hu : ∀ x, sign (U x) = e * character A x)
    (hv : ∀ x, sign (V x) = h * character B x) :
    fourierCoeff (fun x => F x (U x) (V x)) S =
      fourierCoeff (part F false false) S +
      e * fourierCoeff (part F true false) (xorMask S A) +
      h * fourierCoeff (part F false true) (xorMask S B) +
      e*h * fourierCoeff (part F true true) (xorMask (xorMask S A) B) := by
  classical
  have inv (x : Cube ι) :
      F x (U x) (V x) = part F false false x + sign (U x) * part F true false x +
        sign (V x) * part F false true x +
        sign (U x) * sign (V x) * part F true true x := by
    cases h₁ : U x <;> cases h₂ : V x <;> simp [part, sign, h₁, h₂] <;> ring
  have point (x : Cube ι) :
      F x (U x) (V x) * character S x =
        part F false false x * character S x +
        e * (part F true false x * character (xorMask S A) x) +
        h * (part F false true x * character (xorMask S B) x) +
        e*h * (part F true true x * character (xorMask (xorMask S A) B) x) := by
    rw [inv x, hu x, hv x]
    simp only [char_xorMask]
    ring
  unfold fourierCoeff average
  simp_rw [point]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end ParityAlias
```
