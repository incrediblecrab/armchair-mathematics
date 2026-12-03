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
    simp [sign]
    ring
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

set_option backward.isDefEq.respectTransparency false in
private theorem selProdDeriv {A : Type*} (x : Cube A) (s : Finset A) :
    HasDerivAt (fun u : ℝ => ∏ i ∈ s, (1 + u * sign (x i))) (∑ i ∈ s, sign (x i)) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    have h : HasDerivAt (fun u : ℝ => 1 + u * sign (x i)) (sign (x i)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (sign (x i))).const_add (1 : ℝ))
    first
    | simpa [hi, Pi.mul_def, add_comm] using h.mul ih
    | simpa [hi, add_comm] using h.fun_mul ih
    | convert! h.mul ih using 1 <;> simp [hi, Pi.mul_def, add_comm]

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
  change selMean (fun y => selRelabel e f y * character s y) =
    selMean (fun x => f x * character (s.map e.symm.toEmbedding) x)
  rw [← selMeanRelabel e (fun x => f x * character (s.map e.symm.toEmbedding) x)]
  apply congrArg selMean
  funext y
  simp [selRelabel, character]

theorem selDegreeRelabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : Cube A → ℝ) :
    fourierDegree (selRelabel e f) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [selCoeffRelabel] at hn
  simpa only [Finset.card_map] using selCardLeDegree hn

theorem selFallbackBound (w : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ w) ^ (w * 2 ^ w) ≤ (2 : ℝ)⁻¹ ^ w := by
  let t : ℝ := 2 ^ w
  have ht' (n : ℕ) : 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  have ht : 1 ≤ t := ht' w
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hq : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (by
    rw [inv_eq_one_div]
    exact (div_le_one ht0).2 ht)
  have hc : ((2 ^ w : ℕ) : ℝ) = t := by simp [t]
  have hi := inv_pos.mpr ht0
  have hb := one_add_mul_le_pow (a := t⁻¹) (by linarith) (2 ^ w)
  rw [hc, mul_inv_cancel₀ ht0.ne'] at hb
  have hp : (1 - t⁻¹) ^ (2 ^ w) * (1 + t⁻¹) ^ (2 ^ w) ≤ 1 := by
    rw [← mul_pow]
    have h1 : (1 - t⁻¹) * (1 + t⁻¹) ≤ 1 := by nlinarith [sq_nonneg t⁻¹]
    simpa only [one_pow] using
      pow_le_pow_left₀ (mul_nonneg hq (by linarith)) h1 (2 ^ w)
  have h2 := mul_le_mul_of_nonneg_left hb (pow_nonneg hq (2 ^ w))
  have hhalf : (1 - t⁻¹) ^ (2 ^ w) ≤ (2 : ℝ)⁻¹ := by linarith
  rw [Nat.mul_comm w (2 ^ w), pow_mul]
  simpa only [t, inv_pow] using pow_le_pow_left₀ (pow_nonneg hq (2 ^ w)) hhalf w

noncomputable def selFlip {A : Type*} (i : A) (x : Cube A) : Cube A :=
  fun k => if k = i then !(x k) else x k

private noncomputable def selFlipEquiv {A : Type*} (i : A) : Cube A ≃ Cube A where
  toFun := selFlip i
  invFun := selFlip i
  left_inv x := by funext k; by_cases h : k = i <;> simp [selFlip, h]
  right_inv x := by funext k; by_cases h : k = i <;> simp [selFlip, h]

private theorem selSignNot (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem selConstCoeff {A : Type*} [Fintype A] (c : ℝ) {s : Finset A}
    (hs : s.Nonempty) : fourierCoeff (fun _ : Cube A => c) s = 0 := by
  obtain ⟨i, hi⟩ := hs
  have hχ (x : Cube A) : character s (selFlip i x) = -character s x := by
    have ho : (∏ k ∈ s.erase i, sign (selFlip i x k)) = ∏ k ∈ s.erase i, sign (x k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [selFlip, (Finset.mem_erase.mp hk).1]
    calc
      _ = (∏ k ∈ s.erase i, sign (selFlip i x k)) * sign (selFlip i x i) :=
        (Finset.prod_erase_mul s _ hi).symm
      _ = -((∏ k ∈ s.erase i, sign (x k)) * sign (x i)) := by
        rw [ho]
        simp [selFlip, selSignNot]
      _ = _ := congrArg Neg.neg (Finset.prod_erase_mul s _ hi)
  have he := @selAvgEquiv _ _ (selCubeInst A) (selCubeInst A) (selFlipEquiv i)
    (fun x => c * character s x)
  change selMean (fun x => c * character s (selFlip i x)) = selMean (fun x => c * character s x) at he
  change selMean (fun x => c * character s x) = 0
  simp only [hχ, mul_neg, selMean, average, Finset.sum_neg_distrib] at he ⊢
  linarith

private def selRight {A D : Type*} (f : Cube D → ℝ) : Cube (A ⊕ D) → ℝ :=
  selSwitch (fun _ => ()) (fun _ => f)

private theorem selRightResponse {A D : Type*} [Fintype A] [Fintype D] (f : Cube D → ℝ) (u : ℝ) :
    selResponse (selRight (A := A) f) u = selResponse f u :=
  selCommonResponse _ _ _ _ (fun _ => rfl)

private theorem selRightDegree {A D : Type*} [Fintype A] [Fintype D] (f : Cube D → ℝ) :
    fourierDegree (selRight (A := A) f) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [← Finset.toLeft_disjSum_toRight (u := s), selRight, selSwitchCoeff] at hn
  change fourierCoeff (fun _ : Cube A => fourierCoeff f s.toRight) s.toLeft ≠ 0 at hn
  have hl : s.toLeft = ∅ := by
    by_contra he
    exact hn (selConstCoeff _ (Finset.nonempty_iff_ne_empty.mpr he))
  have hr : fourierCoeff f s.toRight ≠ 0 := by
    intro he
    apply hn
    rw [he]
    simp [fourierCoeff, average]
  have hc := congrArg Finset.card (Finset.toLeft_disjSum_toRight (u := s)).symm
  simp only [Finset.card_disjSum, hl, Finset.card_empty, Nat.zero_add] at hc
  rw [hc]
  exact selCardLeDegree hr

private noncomputable def selCopyEquiv {J D : Type*} (j : J) :
    ({p : J × D // p.1 ≠ j} ⊕ D) ≃ J × D where
  toFun := Sum.elim Subtype.val (fun i => (j,i))
  invFun p := if h : p.1 = j then .inr p.2 else .inl ⟨p,h⟩
  left_inv x := by
    cases x with
    | inl p => simp [p.property]
    | inr i => simp
  right_inv := by
    rintro ⟨k,i⟩
    by_cases h : k = j <;> simp [h]

def selCopy {J D : Type*} (f : Cube D → ℝ) (j : J) (x : Cube (J × D)) : ℝ :=
  f (fun i => x (j,i))

theorem selCopyResponse {J D : Type*} [Fintype J] [Fintype D]
    (f : Cube D → ℝ) (j : J) (u : ℝ) : selResponse (selCopy f j) u = selResponse f u := by
  change selResponse (selRelabel (selCopyEquiv (D := D) j) (selRight f)) u = _
  rw [selResponseRelabel, selRightResponse]

theorem selCopyDegree {J D : Type*} [Fintype J] [Fintype D]
    (f : Cube D → ℝ) (j : J) : fourierDegree (selCopy f j) ≤ fourierDegree f :=
  (selDegreeRelabel (selCopyEquiv (D := D) j) (selRight f)).trans (selRightDegree f)

theorem selCopiesReduction {A J D : Type*} [Fintype A] [Fintype J] [Fintype D]
    (σ : Cube A → J) (f : Cube D → ℝ) (hf : IsBoolean f) :
    IsBoolean (selSwitch σ (selCopy f)) ∧
    singletonSum (selSwitch σ (selCopy f)) = singletonSum f ∧
    fourierDegree (selSwitch σ (selCopy f)) ≤ Fintype.card A + fourierDegree f :=
  ⟨selSwitchBoolean σ _ (fun _ _ => hf _),
   selCommonSingleton σ _ f (selCopyResponse f),
   selSwitchDegree σ _ _ (selCopyDegree f)⟩

noncomputable def selFirst (w k : ℕ) (x : Cube (Fin k × Fin w)) : Option (Fin k) :=
  let wins := Finset.univ.filter (fun j : Fin k => ∀ r, x (j,r) = true)
  if h : wins.Nonempty then some (wins.min' h) else none

theorem selFirstReduction {D : Type*} [Fintype D] (w : ℕ) (f : Cube D → ℝ) (hf : IsBoolean f)
    (hw : w ^ 2 * 2 ^ w ≤ fourierDegree f) :
    let G := selSwitch (selFirst w (w * 2 ^ w)) (selCopy f)
    IsBoolean G ∧ singletonSum G = singletonSum f ∧ fourierDegree G ≤ 2 * fourierDegree f := by
  obtain ⟨hB, hS, hd⟩ := selCopiesReduction (selFirst w (w * 2 ^ w)) f hf
  refine ⟨hB, hS, hd.trans ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  have he : w * 2 ^ w * w = w ^ 2 * 2 ^ w := by ring
  omega

noncomputable def selProb {A : Type*} [Fintype A] (event : Cube A → Prop) : ℝ :=
  selMean (fun x => if event x then 1 else 0)

noncomputable def selInfluence {A : Type*} [Fintype A] (f : Cube A → ℝ) (i : A) : ℝ :=
  selProb (fun x => f (selFlip i x) ≠ f x)

private theorem selMeanConst {A : Type*} [Fintype A] (c : ℝ) : selMean (fun _ : Cube A => c) = c := by
  simpa [selResponse, selWeight] using selResponseConst (A := A) c 0

private theorem selMeanMono {A : Type*} [Fintype A] {f g : Cube A → ℝ} (h : ∀ x, f x ≤ g x) :
    selMean f ≤ selMean g := by
  unfold selMean average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

private theorem selProbSplitBound {A B : Type*} [Fintype A] [Fintype B]
    (p : Cube A → Cube B → Prop) (g : Cube A → Prop) (h : ∀ a b, p a b → g a) :
    selProb (fun x : Cube (A ⊕ B) => p (fun a => x (.inl a)) (fun b => x (.inr b))) ≤ selProb g := by
  unfold selProb
  rw [selAvgSplit (fun a b => if p a b then (1 : ℝ) else 0)]
  apply selMeanMono
  intro a
  rw [← selMeanConst (A := B) (if g a then (1 : ℝ) else 0)]
  apply selMeanMono
  intro b
  by_cases hp : p a b
  · simp [hp, h a b hp]
  · by_cases hg : g a <;> simp [hp, hg]

private theorem selFlipLeft {A B : Type*} (i : A) (x : Cube (A ⊕ B)) :
    selFlip (.inl i) x = Sum.elim (selFlip i (fun a => x (.inl a))) (fun b => x (.inr b)) := by
  funext k
  cases k <;> simp [selFlip]

private theorem selFlipRight {A B : Type*} (i : B) (x : Cube (A ⊕ B)) :
    selFlip (.inr i) x = Sum.elim (fun a => x (.inl a)) (selFlip i (fun b => x (.inr b))) := by
  funext k
  cases k <;> simp [selFlip]

theorem selSelectorInfluence {A B J : Type*} [Fintype A] [Fintype B]
    (σ : Cube A → J) (F : J → Cube B → ℝ) (i : A) :
    selInfluence (selSwitch σ F) (.inl i) ≤ selProb (fun a => σ (selFlip i a) ≠ σ a) := by
  simpa only [selInfluence, selSwitch, selFlipLeft, Sum.elim_inl, Sum.elim_inr] using
    selProbSplitBound (fun a b => F (σ (selFlip i a)) b ≠ F (σ a) b)
      (fun a => σ (selFlip i a) ≠ σ a) (by intro a b hn he; exact hn (by rw [he]))

theorem selCopyInfluence {A J D : Type*} [Fintype A] [Fintype J] [Fintype D]
    (σ : Cube A → J) (f : Cube D → ℝ) (j : J) (i : D) :
    selInfluence (selSwitch σ (selCopy f)) (.inr (j,i)) ≤ selProb (fun a => σ a = j) := by
  have h (a : Cube A) (b : Cube (J × D))
      (hn : selCopy f (σ a) (selFlip (j,i) b) ≠ selCopy f (σ a) b) : σ a = j := by
    by_contra hne
    apply hn
    unfold selCopy
    apply congrArg f
    funext k
    have hp : (σ a, k) ≠ (j,i) := fun he => hne (congrArg Prod.fst he)
    simp [selFlip, hp]
  simpa only [selInfluence, selSwitch, selFlipRight, Sum.elim_inl, Sum.elim_inr] using
    selProbSplitBound _ _ h



end Problem
