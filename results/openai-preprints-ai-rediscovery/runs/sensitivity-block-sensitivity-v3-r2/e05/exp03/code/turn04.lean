import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

noncomputable def bdDeriv {I : Type} (f : (I → Bool) → Bool) (i : I)
    (x : I → Bool) : Bool :=
  decide (f (flip x {i}) ≠ f x)

def bdDegLE {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ i, bdDegLE d (bdDeriv f i)

noncomputable def bdMon {I : Type} (A : Finset I) (x : I → Bool) : Bool :=
  decide (∀ i ∈ A, x i = true)

noncomputable def bdEval {I : Type} : List (Finset I) → (I → Bool) → Bool
  | [], _ => false
  | A :: p, x => Bool.xor (bdMon A x) (bdEval p x)

def bdHasANF {I : Type} (d : ℕ) (f : (I → Bool) → Bool) : Prop :=
  ∃ p : List (Finset I), (∀ A ∈ p, A.card ≤ d) ∧ ∀ x, f x = bdEval p x

theorem bd_deg_const {I : Type} (d : ℕ) (b : Bool) :
    bdDegLE d (fun _ : I → Bool => b) := by
  induction d generalizing b with
  | zero => intro x y; rfl
  | succ d ih =>
    intro i
    have hz : bdDeriv (fun _ : I → Bool => b) i = fun _ => false := by
      funext x
      simp [bdDeriv]
    rw [hz]
    exact ih false

theorem bd_deriv_xor {I : Type} (f g : (I → Bool) → Bool) (i : I) :
    bdDeriv (fun x => Bool.xor (f x) (g x)) i =
      fun x => Bool.xor (bdDeriv f i x) (bdDeriv g i x) := by
  funext x
  simp only [bdDeriv]
  cases f (flip x {i}) <;> cases f x <;> cases g (flip x {i}) <;> cases g x <;>
    simp [Bool.xor]

theorem bd_deg_xor {I : Type} (d : ℕ) (f g : (I → Bool) → Bool)
    (hf : bdDegLE d f) (hg : bdDegLE d g) :
    bdDegLE d (fun x => Bool.xor (f x) (g x)) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    change Bool.xor (f x) (g x) = Bool.xor (f y) (g y)
    rw [hf x y, hg x y]
  | succ d ih =>
    intro i
    rw [bd_deriv_xor]
    exact ih _ _ (hf i) (hg i)

theorem bd_mon_insert {I : Type} (i : I) (A : Finset I) (x : I → Bool) :
    bdMon (insert i A) x = (x i && bdMon A x) := by
  classical
  cases h : x i <;> simp [bdMon, Finset.forall_mem_insert, h]

theorem bd_mon_flip_out {I : Type} (A : Finset I) (i : I) (hi : i ∉ A)
    (x : I → Bool) : bdMon A (flip x {i}) = bdMon A x := by
  classical
  have hn (j : I) (hj : j ∈ A) : j ≠ i := fun e => hi (e ▸ hj)
  have he : (∀ j ∈ A, flip x {i} j = true) ↔ ∀ j ∈ A, x j = true := by
    constructor <;> intro h j hj <;> simpa [flip, hn j hj] using h j hj
  simp [bdMon, he]

theorem bd_mon_deriv_in {I : Type} (A : Finset I) (i : I) (hi : i ∈ A) :
    bdDeriv (bdMon A) i = bdMon (A.erase i) := by
  classical
  funext x
  have h (z : I → Bool) : bdMon A z = (z i && bdMon (A.erase i) z) := by
    simpa only [Finset.insert_erase hi] using bd_mon_insert i (A.erase i) z
  rw [bdDeriv, h (flip x {i}), h x, bd_mon_flip_out (A.erase i) i (by simp) x]
  have he : flip x {i} i = !(x i) := by simp [flip]
  rw [he]
  cases x i <;> cases bdMon (A.erase i) x <;> simp

theorem bd_deg_mon {I : Type} (d : ℕ) (A : Finset I) (hA : A.card ≤ d) :
    bdDegLE d (bdMon A) := by
  classical
  induction d generalizing A with
  | zero =>
    have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    intro x y
    simp [bdMon]
  | succ d ih =>
    intro i
    by_cases hi : i ∈ A
    · rw [bd_mon_deriv_in A i hi]
      apply ih
      have hh := Finset.card_erase_lt_of_mem hi
      omega
    · have he : bdDeriv (bdMon A) i = fun _ => false := by
        funext x
        simp [bdDeriv, bd_mon_flip_out A i hi x]
      rw [he]
      exact bd_deg_const d false

theorem bd_deg_eval {I : Type} (p : List (Finset I)) (d : ℕ)
    (hp : ∀ A ∈ p, A.card ≤ d) : bdDegLE d (bdEval p) := by
  induction p with
  | nil => exact bd_deg_const d false
  | cons A p ih =>
    exact bd_deg_xor d _ _ (bd_deg_mon d A (hp A (by simp)))
      (ih (fun B hB => hp B (List.mem_cons_of_mem _ hB)))

theorem bd_deg_of_anf {I : Type} (d : ℕ) (f : (I → Bool) → Bool)
    (h : bdHasANF d f) : bdDegLE d f := by
  obtain ⟨p, hp, he⟩ := h
  rw [funext he]
  exact bd_deg_eval p d hp

theorem bd_eval_append {I : Type} (p q : List (Finset I)) (x : I → Bool) :
    bdEval (p ++ q) x = Bool.xor (bdEval p x) (bdEval q x) := by
  induction p with
  | nil => simp [bdEval]
  | cons A p ih =>
    simp only [List.cons_append, bdEval, ih]
    cases bdMon A x <;> cases bdEval p x <;> cases bdEval q x <;> rfl

theorem bd_eval_var {I : Type} (i : I) (p : List (Finset I)) (x : I → Bool) :
    bdEval (p.map (insert i)) x = (x i && bdEval p x) := by
  classical
  induction p with
  | nil => simp [bdEval]
  | cons A p ih =>
    simp only [List.map_cons, bdEval, bd_mon_insert, ih]
    cases x i <;> simp

theorem bd_anf_const {I : Type} (d : ℕ) (b : Bool) :
    bdHasANF d (fun _ : I → Bool => b) := by
  cases b
  · exact ⟨[], by simp, fun _ => rfl⟩
  · refine ⟨[∅], by simp, ?_⟩
    intro x
    simp [bdEval, bdMon]

theorem bd_anf_xor {I : Type} {d : ℕ} {f g : (I → Bool) → Bool}
    (hf : bdHasANF d f) (hg : bdHasANF d g) :
    bdHasANF d (fun x => Bool.xor (f x) (g x)) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hh⟩ := hg
  refine ⟨p ++ q, ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.mp hA with h | h
    · exact hp A h
    · exact hq A h
  · intro x
    rw [bd_eval_append, he, hh]

theorem bd_anf_var {I : Type} {d : ℕ} {f : (I → Bool) → Bool}
    (i : I) (hf : bdHasANF d f) :
    bdHasANF (d + 1) (fun x => x i && f x) := by
  classical
  obtain ⟨p, hp, he⟩ := hf
  refine ⟨p.map (insert i), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hp _ hA) 1)
  · intro x
    rw [bd_eval_var, he]

noncomputable def bdMask {I : Type} (S : Finset I) (x : I → Bool) (i : I) : Bool :=
  if i ∈ S then x i else false

theorem bd_mask_step {I : Type} (f : (I → Bool) → Bool) (S : Finset I)
    (i : I) (hi : i ∉ S) (x : I → Bool) :
    f (bdMask (insert i S) x) =
      Bool.xor (f (bdMask S x)) (x i && bdDeriv f i (bdMask S x)) := by
  classical
  cases hx : x i with
  | false =>
    have he : bdMask (insert i S) x = bdMask S x := by
      funext j
      by_cases hj : j = i
      · subst j; simp [bdMask, hi, hx]
      · simp [bdMask, hj]
    simp [he, hx]
  | true =>
    have he : bdMask (insert i S) x = flip (bdMask S x) {i} := by
      funext j
      by_cases hj : j = i
      · subst j; simp [bdMask, hi, hx, flip]
      · simp [bdMask, hj, flip]
    rw [he]
    simp only [hx, Bool.true_and, bdDeriv]
    cases f (flip (bdMask S x) {i}) <;> cases f (bdMask S x) <;> simp

theorem bd_anf_on_mask {I : Type} (d : ℕ) (f : (I → Bool) → Bool)
    (hf : bdDegLE d f) (S : Finset I) :
    bdHasANF d (fun x => f (bdMask S x)) := by
  classical
  induction d generalizing f S with
  | zero =>
    have he : (fun x => f (bdMask S x)) = fun _ => f (fun _ => false) := by
      funext x
      exact hf _ _
    rw [he]
    exact bd_anf_const 0 _
  | succ d ih =>
    induction S using Finset.induction_on with
    | empty =>
      simpa [bdMask] using bd_anf_const (I := I) (d + 1) (f (fun _ => false))
    | @insert i S hi hs =>
      simpa only [bd_mask_step f S i hi] using
        bd_anf_xor hs (bd_anf_var i (ih (bdDeriv f i) (hf i) S))

theorem bd_iff_anf {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool) :
    bdDegLE d f ↔ bdHasANF d f := by
  constructor
  · intro h
    simpa [bdMask] using bd_anf_on_mask d f h (Finset.univ : Finset I)
  · exact bd_deg_of_anf d f



end Problem
