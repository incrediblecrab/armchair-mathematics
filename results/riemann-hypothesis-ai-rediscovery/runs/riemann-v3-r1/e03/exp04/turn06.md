```lean
open scoped ComplexConjugate BigOperators
open InnerProductSpace

abbrev MellinNode := {z : ℂ // 0 < z.re}

def mellinDen (x y : MellinNode) : ℂ := (x : ℂ) + conj (y : ℂ)

def mellinFactor (t x : MellinNode) : ℂ :=
  ((x : ℂ) - (t : ℂ)) / mellinDen x t

theorem mellinDen_ne (x y : MellinNode) : mellinDen x y ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [mellinDen, Complex.add_re, Complex.conj_re, Complex.zero_re] at hh
  linarith [x.property, y.property]

theorem mellinFactor_ne {t x : MellinNode} (h : x ≠ t) : mellinFactor t x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (fun e => h (Subtype.ext e))) (mellinDen_ne x t)

theorem mellin_cauchy_update (x y t : MellinNode) (u v w : ℂ) (hw : w ≠ 0) :
    u * conj v / mellinDen x y -
      ((w * conj v / mellinDen t y) / (w * conj w / mellinDen t t)) *
        (u * conj w / mellinDen x t) =
    (mellinFactor t x * u) * conj (mellinFactor t y * v) / mellinDen x y := by
  have hcw : conj w ≠ 0 := by
    intro h
    exact hw (by simpa using congrArg (fun a : ℂ => conj a) h)
  have hd (a b : MellinNode) : (a : ℂ) + conj (b : ℂ) ≠ 0 := mellinDen_ne a b
  have hflip : conj (y : ℂ) + (t : ℂ) ≠ 0 := by
    simpa only [add_comm] using hd t y
  simp only [mellinFactor, mellinDen, map_mul, map_div₀, map_sub, map_add, Complex.conj_conj]
  field_simp [hd, hflip, hw, hcw] <;> ring

theorem mellin_project_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : MellinNode → E) (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) :
    ∃ r : MellinNode → E,
      (∀ x y, inner ℂ (r x) (r y) =
        (∏ t ∈ T, mellinFactor t x) * conj (∏ t ∈ T, mellinFactor t y) / mellinDen x y) ∧
      ∀ f : E, (∀ t ∈ T, inner ℂ (k t) f = 0) →
        ∀ x, inner ℂ (r x) f = inner ℂ (k x) f := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨k, by simpa using hk, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨r, hr, hkeep⟩ := ih
    let A (x : MellinNode) := ∏ q ∈ T, mellinFactor q x
    have hu : A t ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      apply mellinFactor_ne
      rintro rfl
      exact ht hq
    have hcu : conj (A t) ≠ 0 := by
      intro h
      exact hu (by simpa using congrArg (fun a : ℂ => conj a) h)
    have hself : inner ℂ (r t) (r t) ≠ 0 := by
      rw [hr t t]
      exact div_ne_zero (mul_ne_zero hu hcu) (mellinDen_ne t t)
    let c (x : MellinNode) := inner ℂ (r t) (r x) / inner ℂ (r t) (r t)
    have hz (y : MellinNode) : inner ℂ (r t) (r y - c y • r t) = 0 := by
      rw [inner_sub_right, inner_smul_right]
      dsimp only [c]
      field_simp [hself]
    refine ⟨fun x => r x - c x • r t, ?_, ?_⟩
    · intro x y
      rw [inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]
      dsimp only [c]
      rw [hr x y, hr t y, hr t t, hr x t]
      simp only [Finset.prod_insert ht]
      exact mellin_cauchy_update x y t (A x) (A y) (A t) hu
    · intro f hf x
      have h := hkeep f (fun w hw => hf w (Finset.mem_insert_of_mem hw))
      rw [inner_sub_left, inner_smul_left, h t, hf t (Finset.mem_insert_self _ _),
        mul_zero, sub_zero, h x]

#check norm_sub_sq
#check inner_self_eq_norm_sq_to_K
#check norm_inner_le_norm
#check Complex.re_le_norm
#check norm_inner_self
```
