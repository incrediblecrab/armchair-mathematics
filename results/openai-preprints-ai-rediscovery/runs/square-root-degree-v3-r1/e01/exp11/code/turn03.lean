import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


attribute [local instance] Classical.propDecidable

private noncomputable def selMean {A : Type*} [Fintype A] (f : Cube A → ℝ) : ℝ :=
  average f

private def selSplit (A B : Type*) : Cube (A ⊕ B) ≃ Cube A × Cube B where
  toFun x := (fun a => x (.inl a), fun b => x (.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := by cases x; rfl

private theorem selAvgEquiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : B → ℝ) : average (fun x => f (e x)) = average f := by
  simp only [average, Fintype.card_congr e, e.sum_comp]

private theorem selAvgSplit {A B : Type*} [Fintype A] [Fintype B]
    (h : Cube A → Cube B → ℝ) :
    selMean (fun x : Cube (A ⊕ B) =>
      h (fun a => x (.inl a)) (fun b => x (.inr b))) =
    selMean (fun a => selMean (h a)) := by
  calc
    _ = average (fun z : Cube A × Cube B => h z.1 z.2) := by
      exact @selAvgEquiv _ _ _ _ (selSplit A B) (fun z => h z.1 z.2)
    _ = _ := by
      simp only [selMean, average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
        ← Finset.mul_sum, mul_inv_rev]
      ring

private theorem selWeightedSplit {A B : Type*} [Fintype A] [Fintype B]
    (F : Cube A → Cube B → ℝ) (p : Cube A → ℝ) (q : Cube B → ℝ) :
    selMean (fun x : Cube (A ⊕ B) =>
      F (fun a => x (.inl a)) (fun b => x (.inr b)) *
        (p (fun a => x (.inl a)) * q (fun b => x (.inr b)))) =
    selMean (fun a => selMean (fun b => F a b * q b) * p a) := by
  rw [selAvgSplit (fun a b => F a b * (p a * q b))]
  apply congrArg selMean
  funext a
  calc
    _ = selMean (fun b => (F a b * q b) * p a) := by
      apply congrArg selMean
      funext b
      ring
    _ = _ := by simp only [selMean, average, ← Finset.sum_mul]; ring

def selSwitch {A B J : Type*} (σ : Cube A → J) (F : J → Cube B → ℝ)
    (x : Cube (A ⊕ B)) : ℝ :=
  F (σ (fun a => x (.inl a))) (fun b => x (.inr b))

theorem selSwitchBoolean {A B J : Type*} (σ : Cube A → J) (F : J → Cube B → ℝ)
    (h : ∀ j, IsBoolean (F j)) : IsBoolean (selSwitch σ F) :=
  fun _ => h _ _

theorem selSwitchCoeff {A B J : Type*} [Fintype A] [Fintype B]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (s : Finset A) (t : Finset B) :
    fourierCoeff (selSwitch σ F) (s.disjSum t) =
      fourierCoeff (fun a => fourierCoeff (F (σ a)) t) s := by
  simpa only [fourierCoeff, selMean, selSwitch, character, Finset.prod_disjSum] using
    selWeightedSplit (fun a => F (σ a)) (character s) (character t)

private theorem selCardLeDegree {A : Type*} [Fintype A] {f : Cube A → ℝ}
    {s : Finset A} (h : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  unfold fourierDegree
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem selSwitchDegree {A B J : Type*} [Fintype A] [Fintype B]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (d : ℕ)
    (hd : ∀ j, fourierDegree (F j) ≤ d) :
    fourierDegree (selSwitch σ F) ≤ Fintype.card A + d := by
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  have hb : s.toRight.card ≤ d := by
    by_contra! h
    have hz (a : Cube A) : fourierCoeff (F (σ a)) s.toRight = 0 := by
      by_contra hne
      exact (Nat.not_le_of_lt h) ((selCardLeDegree hne).trans (hd _))
    apply hn
    rw [← Finset.toLeft_disjSum_toRight (u := s), selSwitchCoeff]
    rw [show (fun a => fourierCoeff (F (σ a)) s.toRight) = (fun _ => 0) from funext hz]
    simp [fourierCoeff, average]
  calc
    s.card = s.toLeft.card + s.toRight.card := by
      simpa only [Finset.card_disjSum] using
        congrArg Finset.card (Finset.toLeft_disjSum_toRight (u := s)).symm
    _ ≤ _ := Nat.add_le_add (Finset.card_le_univ _) hb

noncomputable def selWeight {A : Type*} [Fintype A] (u : ℝ) (x : Cube A) : ℝ :=
  ∏ i, (1 + u * sign (x i))

noncomputable def selResponse {A : Type*} [Fintype A] (f : Cube A → ℝ) (u : ℝ) : ℝ :=
  selMean (fun x => f x * selWeight u x)

theorem selSwitchResponse {A B J : Type*} [Fintype A] [Fintype B]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (u : ℝ) :
    selResponse (selSwitch σ F) u =
      selResponse (fun a => selResponse (F (σ a)) u) u := by
  simpa only [selResponse, selSwitch, selWeight, Fintype.prod_sum_type] using
    selWeightedSplit (fun a => F (σ a)) (selWeight u) (selWeight u)

private theorem selWeightMean {A : Type*} [Fintype A] (u : ℝ) :
    selMean (fun x : Cube A => selWeight u x) = 1 := by
  have hb : (∑ b : Bool, 1 + u * sign b) = 2 := by
    rw [Fintype.sum_bool]
    simp [sign] <;> ring
  have hs : (∑ x : Cube A, ∏ i, (1 + u * sign (x i))) = (2 : ℝ) ^ Fintype.card A := by
    calc
      _ = ∏ _i : A, ∑ b : Bool, (1 + u * sign b) :=
        (Fintype.prod_sum (fun (_ : A) (b : Bool) => 1 + u * sign b)).symm
      _ = _ := by simp [hb]
  unfold selMean average selWeight
  rw [hs]
  simp [Cube, Fintype.card_fun]

theorem selResponseConst {A : Type*} [Fintype A] (c u : ℝ) :
    selResponse (fun _ : Cube A => c) u = c := by
  calc
    _ = c * selMean (fun x : Cube A => selWeight u x) := by
      simp only [selResponse, selMean, average, ← Finset.mul_sum]
      ring
    _ = _ := by rw [selWeightMean, mul_one]

theorem selCommonResponse {A B J : Type*} [Fintype A] [Fintype B]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (u c : ℝ)
    (h : ∀ j, selResponse (F j) u = c) : selResponse (selSwitch σ F) u = c := by
  rw [selSwitchResponse]
  simpa only [h] using (selResponseConst (A := A) c u)

#check HasDerivAt.fun_sum
#check HasDerivAt.sum
#check HasDerivAt.fun_prod
#check HasDerivAt.prod
#check HasDerivAt.const_mul
#check HasDerivAt.mul_const
#check HasDerivAt.deriv
#check Equiv.arrowCongr
#check Equiv.sumCompl
#check Equiv.sumCompl_apply_inl



end Problem
