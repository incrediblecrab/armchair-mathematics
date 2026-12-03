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

private noncomputable abbrev selCubeInst (A : Type*) [Fintype A] : Fintype (Cube A) :=
  inferInstance

private noncomputable def selMean {A : Type*} [Fintype A] (f : Cube A → ℝ) : ℝ :=
  @average _ (selCubeInst A) f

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
      exact @selAvgEquiv _ _ (selCubeInst (A ⊕ B)) _ (selSplit A B) (fun z => h z.1 z.2)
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
  have hb : (∑ b : Bool, (1 + u * sign b)) = 2 := by
    rw [Fintype.sum_bool]
    simp [sign] <;> ring
  have hs : (∑ x : Cube A, ∏ i, (1 + u * sign (x i))) = (2 : ℝ) ^ Fintype.card A := by
    calc
      _ = ∏ _i : A, ∑ b : Bool, (1 + u * sign b) :=
        (Fintype.prod_sum (fun (_ : A) (b : Bool) => 1 + u * sign b)).symm
      _ = _ := by simp only [hb, Finset.prod_const, Finset.card_univ]
  unfold selMean average selWeight
  rw [hs]
  simp [Cube]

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

private theorem selProdDeriv {A : Type*} (x : Cube A) (s : Finset A) :
    HasDerivAt (fun u : ℝ => ∏ i ∈ s, (1 + u * sign (x i))) (∑ i ∈ s, sign (x i)) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    have h : HasDerivAt (fun u : ℝ => 1 + u * sign (x i)) (sign (x i)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (sign (x i))).const_add (1 : ℝ))
    simpa [hi, add_comm] using h.mul ih

theorem selResponseDeriv {A : Type*} [Fintype A] (f : Cube A → ℝ) :
    HasDerivAt (selResponse f) (singletonSum f) 0 := by
  have hx (x : Cube A) : HasDerivAt (fun u : ℝ => f x * selWeight u x)
      (f x * ∑ i, sign (x i)) 0 :=
    (selProdDeriv x Finset.univ).const_mul _
  have he : singletonSum f =
      (Fintype.card (Cube A) : ℝ)⁻¹ * ∑ x, (f x * ∑ i, sign (x i)) := by
    unfold singletonSum fourierCoeff average character
    simp only [Finset.prod_singleton, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he]
  exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Cube A))) (fun x _ => hx x)).const_mul _

theorem selCommonSingleton {A B D J : Type*} [Fintype A] [Fintype B] [Fintype D]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (f : Cube D → ℝ)
    (h : ∀ j u, selResponse (F j) u = selResponse f u) :
    singletonSum (selSwitch σ F) = singletonSum f := by
  have he : selResponse (selSwitch σ F) = selResponse f :=
    funext fun u => selCommonResponse σ F u _ (fun j => h j u)
  calc
    _ = deriv (selResponse (selSwitch σ F)) 0 := (selResponseDeriv _).deriv.symm
    _ = _ := by rw [he, (selResponseDeriv f).deriv]

def selRelabel {A B : Type*} (e : A ≃ B) (f : Cube A → ℝ) (y : Cube B) : ℝ :=
  f (fun a => y (e a))

private theorem selMeanRelabel {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : Cube A → ℝ) : selMean (selRelabel e f) = selMean f :=
  @selAvgEquiv _ _ (selCubeInst B) (selCubeInst A) (e.symm.arrowCongr (Equiv.refl Bool)) f

theorem selResponseRelabel {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : Cube A → ℝ) (u : ℝ) : selResponse (selRelabel e f) u = selResponse f u := by
  unfold selResponse
  calc
    _ = selMean (selRelabel e (fun x => f x * selWeight u x)) := by
      apply congrArg selMean
      funext y
      exact congrArg (fun z => f (fun a => y (e a)) * z)
        (e.prod_comp (fun b => 1 + u * sign (y b))).symm
    _ = _ := selMeanRelabel _ _

theorem selCoeffRelabel {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : Cube A → ℝ) (s : Finset B) :
    fourierCoeff (selRelabel e f) s = fourierCoeff f (s.map e.symm.toEmbedding) := by
  simpa only [selMean, selRelabel, character, fourierCoeff, Finset.prod_map,
    Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
    selMeanRelabel e (fun x => f x * character (s.map e.symm.toEmbedding) x)

theorem selDegreeRelabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : Cube A → ℝ) :
    fourierDegree (selRelabel e f) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [selCoeffRelabel] at hn
  simpa only [Finset.card_map] using selCardLeDegree hn



end Problem
