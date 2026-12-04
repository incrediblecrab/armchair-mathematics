```lean
namespace PortMatching

abbrev Word (n : ℕ) := Fin n → Bool

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def prefixSign {n} (i : Fin n) (x : Word n) : ℝ :=
  ∏ j ∈ Finset.Iio i, bitSign (x j)

private theorem sign_flip {n} (i j : Fin n) (x : Word n) :
    prefixSign i (flip x {j}) =
      (if j < i then (-1 : ℝ) else 1) * prefixSign i x := by
  classical
  have H (k : Fin n) : bitSign (flip x {j} k) =
      (if k = j then (-1 : ℝ) else 1) * bitSign (x k) := by
    by_cases e : k = j
    · subst k
      cases h : x j <;> simp [flip, bitSign, h]
    · simp [flip, e]
  unfold prefixSign
  simp_rw [H]
  rw [Finset.prod_mul_distrib]
  simp

private theorem sign_self {n} (i : Fin n) (x : Word n) :
    prefixSign i x * prefixSign i x = 1 := by
  have H (b : Bool) : bitSign b * bitSign b = 1 := by
    cases b <;> norm_num [bitSign]
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  simp [H]

private theorem abs_sign {n} (i : Fin n) (x : Word n) :
    |prefixSign i x| = 1 := by
  rw [← Real.sqrt_sq_eq_abs, pow_two, sign_self, Real.sqrt_one]

private noncomputable def step {n} (p : Fin n → ℝ) (w : Bool → ℝ)
    (i : Fin n) (z : Word n → ℝ) (x : Word n) : ℝ :=
  prefixSign i x * (p i * w (x i)) * z (flip x {i})

private noncomputable def D {n} (p : Fin n → ℝ) (w : Bool → ℝ)
    (z : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ i, step p w i z x

private theorem diagonal {n} (p : Fin n → ℝ) (w : Bool → ℝ)
    (i : Fin n) (z : Word n → ℝ) (x : Word n) :
    step p w i (step p w i z) x =
      (w false * w true) * p i ^ 2 * z x := by
  classical
  have back : flip (flip x {i}) {i} = x := by
    funext k
    by_cases h : k = i <;> simp [flip, h]
  have entry : flip x {i} i = !(x i) := by simp [flip]
  have W (b : Bool) : w b * w (!b) = w false * w true := by
    cases b <;> simp [mul_comm]
  unfold step
  rw [sign_flip, if_neg (lt_irrefl i), one_mul, back, entry]
  calc
    _ = (prefixSign i x * prefixSign i x) *
          (w (x i) * w (!(x i))) * p i ^ 2 * z x := by ring
    _ = _ := by rw [sign_self, W, one_mul]

private theorem anticommute {n} (p : Fin n → ℝ) (w : Bool → ℝ)
    (z : Word n → ℝ) (x : Word n) (i j : Fin n) (ne : i ≠ j) :
    step p w i (step p w j z) x = -step p w j (step p w i z) x := by
  classical
  have sw : flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> simp [flip, a, b, ne, Ne.symm ne]
  have a : flip x {i} j = x j := by simp [flip, Ne.symm ne]
  have b : flip x {j} i = x i := by simp [flip, ne]
  simp only [step, sign_flip, sw, a, b]
  rcases lt_or_gt_of_ne ne with h | h <;>
    simp [h, not_lt_of_ge h.le] <;> ring

private theorem square {n} (p : Fin n → ℝ) (w : Bool → ℝ)
    (z : Word n → ℝ) (x : Word n) :
    D p w (D p w z) x =
      ((w false * w true) * (∑ i, p i ^ 2)) * z x := by
  classical
  let t (i j : Fin n) := step p w i (step p w j z) x
  have expand : D p w (D p w z) x = ∑ i, ∑ j, t i j := by
    simp [D, step, t, Finset.mul_sum]
  have pair (i j : Fin n) : t i j + t j i =
      if j = i then 2 * ((w false * w true) * p i ^ 2 * z x) else 0 := by
    by_cases e : j = i
    · subst j
      simp [t, diagonal, two_mul]
    · rw [if_neg e, add_eq_zero_iff_eq_neg]
      exact anticommute p w z x i j (Ne.symm e)
  have H : (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t j i) =
      2 * (((w false * w true) * (∑ i, p i ^ 2)) * z x) := calc
    _ = ∑ i, ∑ j, (t i j + t j i) := by simp only [Finset.sum_add_distrib]
    _ = ∑ i, 2 * ((w false * w true) * p i ^ 2 * z x) := by simp [pair]
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]
  have swap : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j := Finset.sum_comm
  rw [swap] at H
  rw [expand]
  linarith only [H]

noncomputable def cost {n} (g : Word n → Bool) (p : Fin n → ℝ)
    (w : Bool → ℝ) (x : Word n) : ℝ :=
  ∑ i, if g (flip x {i}) ≠ g x then p i * w (x i) else 0

private theorem row {n} (g : Word n → Bool) (p : Fin n → ℝ) (w : Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 ≤ w b)
    (z : Word n → ℝ) (x : Word n) (M : ℝ)
    (zero : ∀ i, g (flip x {i}) = g x → z (flip x {i}) = 0)
    (bound : ∀ i, g (flip x {i}) ≠ g x → |z (flip x {i})| ≤ M) :
    |D p w z x| ≤ cost g p w x * M := by
  classical
  calc
    _ ≤ ∑ i, |step p w i z x| := by
      simpa only [D, Real.norm_eq_abs] using
        norm_sum_le (Finset.univ : Finset (Fin n)) (fun i => step p w i z x)
    _ ≤ _ := by
      unfold cost
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      by_cases e : g (flip x {i}) ≠ g x
      · simp only [if_pos e, step, abs_mul, abs_sign, one_mul,
          abs_of_nonneg (hp i), abs_of_nonneg (hw (x i))]
        exact mul_le_mul_of_nonneg_left (bound i e) (mul_nonneg (hp i) (hw _))
      · simp [step, e, zero i (not_ne_iff.mp e)]

private theorem kernel_zero {n} (g : Word n → Bool) (p : Fin n → ℝ)
    (w U : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 ≤ w b)
    (hU : ∀ b, 0 ≤ U b) (budget : ∀ x, cost g p w x ≤ U (g x))
    (c : Bool) (gap : U c * U (!c) < (w false * w true) * ∑ i, p i ^ 2)
    (z : Word n → ℝ) (supp : ∀ y, g y ≠ c → z y = 0)
    (ker : ∀ y, g y = c → D p w z y = 0) : ∀ y, z y = 0 := by
  classical
  obtain ⟨x, _, mx⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Word n)) (fun y => |z y|) Finset.univ_nonempty
  have maxval (y : Word n) : |z y| ≤ |z x| := mx y (Finset.mem_univ _)
  by_cases zx : z x = 0
  · intro y
    simpa [zx] using maxval y
  exfalso
  have xc : g x = c := by
    by_contra h
    exact zx (supp x h)
  have inner (y : Word n) (hy : g y ≠ c) :
      |D p w z y| ≤ U (!c) * |z x| := by
    have color : g y = !c := by
      cases e : g y <;> cases c <;> simp_all
    have B := row g p w hp hw z y |z x|
      (fun i eq => supp _ (fun h => hy (eq.symm.trans h)))
      (fun i _ => maxval _)
    exact B.trans (mul_le_mul_of_nonneg_right (color ▸ budget y) (abs_nonneg _))
  have outer := row g p w hp hw (D p w z) x (U (!c) * |z x|)
    (fun i eq => ker _ (eq.trans xc))
    (fun i ne => inner _ (fun h => ne (h.trans xc.symm)))
  have nonneg : 0 ≤ (w false * w true) * ∑ i, p i ^ 2 :=
    mul_nonneg (mul_nonneg (hw _) (hw _)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [square, abs_mul, abs_of_nonneg nonneg] at outer
  have fin := outer.trans (mul_le_mul_of_nonneg_right (xc ▸ budget x)
    (mul_nonneg (hU (!c)) (abs_nonneg (z x))))
  rw [← mul_assoc] at fin
  exact (not_lt_of_ge fin) (mul_lt_mul_of_pos_right gap (abs_pos.mpr zx))

/-- Zero-price directions are not needed in the Hall neighborhood. -/
theorem monochromatic_hall_on_support {n} (g : Word n → Bool) (p : Fin n → ℝ)
    (w U : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 ≤ w b)
    (hU : ∀ b, 0 ≤ U b) (budget : ∀ x, cost g p w x ≤ U (g x))
    (c : Bool) (gap : U c * U (!c) < (w false * w true) * ∑ i, p i ^ 2)
    (S : Finset (Word n)) (mono : ∀ x ∈ S, g x = c) :
    S.card ≤ (Finset.univ.filter fun y : Word n =>
      g y = c ∧ ∃ i : Fin n, p i ≠ 0 ∧ flip y {i} ∈ S).card := by
  classical
  let N := Finset.univ.filter fun y : Word n =>
    g y = c ∧ ∃ i : Fin n, p i ≠ 0 ∧ flip y {i} ∈ S
  let pad (v : S → ℝ) (x : Word n) := if h : x ∈ S then v ⟨x, h⟩ else 0
  have pa (a b : S → ℝ) (x : Word n) :
      pad (a + b) x = pad a x + pad b x := by
    by_cases h : x ∈ S <;> simp [pad, h]
  have ps (r : ℝ) (a : S → ℝ) (x : Word n) :
      pad (r • a) x = r * pad a x := by
    by_cases h : x ∈ S <;> simp [pad, h]
  let F : (S → ℝ) →ₗ[ℝ] (N → ℝ) := {
    toFun := fun v y => D p w (pad v) y.val
    map_add' := by
      intro a b
      funext y
      change D p w (pad (a+b)) y.val = D p w (pad a) y.val + D p w (pad b) y.val
      simp only [D, step, pa, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      funext y
      change D p w (pad (r • a)) y.val = r * D p w (pad a) y.val
      simp only [D, step, ps, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring }
  have inj : Function.Injective F := by
    intro a b eq
    have nul : F (a-b) = 0 := by rw [map_sub, eq, sub_self]
    have K := kernel_zero g p w U hp hw hU budget c gap (pad (a-b))
      (by
        intro y hy
        have h : y ∉ S := fun hs => hy (mono y hs)
        simp [pad, h])
      (by
        intro y hy
        by_cases h : y ∈ N
        · exact congrFun nul ⟨y, h⟩
        · unfold D
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : p i = 0
          · simp [step, hi]
          · have out : flip y {i} ∉ S := fun hs =>
                h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, i, hi, hs⟩)
            simp [step, pad, out])
    funext j
    simpa [pad, j.property, sub_eq_zero] using K j.val
  change S.card ≤ N.card
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem monochromatic_hall {n} (g : Word n → Bool) (p : Fin n → ℝ)
    (w U : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 ≤ w b)
    (hU : ∀ b, 0 ≤ U b) (budget : ∀ x, cost g p w x ≤ U (g x))
    (c : Bool) (gap : U c * U (!c) < (w false * w true) * ∑ i, p i ^ 2)
    (S : Finset (Word n)) (mono : ∀ x ∈ S, g x = c) :
    S.card ≤ (Finset.univ.filter fun y : Word n =>
      g y = c ∧ ∃ i : Fin n, flip y {i} ∈ S).card := by
  classical
  refine (monochromatic_hall_on_support g p w U hp hw hU budget c gap S mono).trans
    (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨hyc, i, _, hi⟩ := (Finset.mem_filter.mp hy).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, i, hi⟩

end PortMatching
```
