```lean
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
```
