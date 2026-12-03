```lean
namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def Weights.transport {I A B : Type} (w : Weights I A) (φ : A → B) : Weights I B where
  bias t := φ (w.bias t)
  input t v := φ (w.input t v)
  lin t i := φ (w.lin t i)
  quad t i j := φ (w.quad t i j)

def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → ℕ → ℕ → A
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

def readout {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (sel : Fin s → A) : A :=
  ∑ t : Fin s, sel t * (w.bias t + ∑ k ∈ Finset.range d, history w x s t k)

theorem readout_onehot {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (o : Fin s) :
    readout s d w x (fun t => if t = o then 1 else 0) =
      w.bias o + ∑ k ∈ Finset.range d, history w x s o k := by
  classical
  unfold readout
  rw [Finset.sum_eq_single o]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem history_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (w : Weights I A) (x : I → A) (t i k : ℕ) :
    φ (history w x t i k) =
      history (w.transport φ) (fun v => φ (x v)) t i k := by
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    by_cases hi : i = t
    · subst i
      by_cases hk : k = 0 <;>
        simp [history, newLayer, Weights.transport, hk, map_sum, ih]
    · simp [history, hi, ih]

-- The extra slot makes the indexing total even when the budget is zero.
inductive Atom (s : ℕ) (I : Type) where
  | bias (t : Fin (s + 1))
  | input (t : Fin (s + 1)) (v : I)
  | lin (t i : Fin (s + 1))
  | quad (t i j : Fin (s + 1))
  | select (o : Fin s)
  deriving Fintype

def slot (s t : ℕ) : Fin (s + 1) :=
  ⟨min t s, Nat.lt_succ_of_le (min_le_right _ _)⟩

def atomWeights {I A : Type} (s : ℕ) (a : Atom s I → A) : Weights I A where
  bias t := a (.bias (slot s t))
  input t v := a (.input (slot s t) v)
  lin t i := a (.lin (slot s t) (slot s i))
  quad t i j := a (.quad (slot s t) (slot s i) (slot s j))

def value {I A : Type} {s : ℕ} (w : Weights I A) (sel : Fin s → A) : Atom s I → A
  | .bias t => w.bias t
  | .input t v => w.input t v
  | .lin t i => w.lin t i
  | .quad t i j => w.quad t i j
  | .select t => sel t

def core {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (a : Atom s I → A) (x : I → A) : A :=
  readout s d (atomWeights s a) x (fun t => a (.select t))

theorem newLayer_row_congr {I A : Type} [Fintype I] [CommSemiring A]
    (w w' : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ)
    (hu : ∀ v, w.input t v = w'.input t v)
    (hl : ∀ i < t, w.lin t i = w'.lin t i)
    (hq : ∀ i < t, ∀ j < t, w.quad t i j = w'.quad t i j) :
    newLayer w x t H k = newLayer w' x t H k := by
  unfold newLayer
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · rw [show w.input t = w'.input t from funext hu]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hl i (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]

theorem value_history {I A : Type} [Fintype I] [CommSemiring A] {s : ℕ}
    (w : Weights I A) (sel : Fin s → A) (x : I → A) (t : ℕ) (ht : t ≤ s) :
    history (atomWeights s (value w sel)) x t = history w x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t ≤ s := by omega
    have row (H : ℕ → ℕ → A) (k : ℕ) :
        newLayer (atomWeights s (value w sel)) x t H k = newLayer w x t H k := by
      apply newLayer_row_congr
      · intro v
        simp [atomWeights, value, slot, min_eq_left ht']
      · intro i hi
        simp [atomWeights, value, slot, min_eq_left ht', min_eq_left (hi.le.trans ht')]
      · intro i hi j hj
        simp [atomWeights, value, slot, min_eq_left ht', min_eq_left (hi.le.trans ht'),
          min_eq_left (hj.le.trans ht')]
    funext i k
    simp only [history, ih ht', row]

theorem core_value {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (sel : Fin s → A) (x : I → A) :
    core s d (value w sel) x = readout s d w x sel := by
  unfold core readout
  rw [value_history w sel x s (le_refl _)]
  apply Finset.sum_congr rfl
  intro t _
  change sel t * (w.bias (min t.val s) + _) = _
  rw [min_eq_left t.isLt.le]

theorem core_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (s d : ℕ) (a : Atom s I → A) (x : I → A) :
    φ (core s d a x) = core s d (fun z => φ (a z)) (fun v => φ (x v)) := by
  simp only [core, readout, map_sum, map_mul, map_add, history_map] <;> rfl

noncomputable def genericPoly (I R : Type) [Fintype I] [CommSemiring R] (s d : ℕ) :
    MvPolynomial (Atom s I ⊕ I) R :=
  core s d (fun a => X (.inl a)) (fun v => X (.inr v))

theorem generic_specializes {I R A : Type} [Fintype I] [CommSemiring R]
    [CommSemiring A] [Algebra R A] (s d : ℕ)
    (w : Weights I A) (sel : Fin s → A) (x : I → A) :
    aeval (Sum.elim (value w sel) x) (genericPoly I R s d) = readout s d w x sel := by
  let θ : Atom s I ⊕ I → A := Sum.elim (value w sel) x
  let φ : MvPolynomial (Atom s I ⊕ I) R →ₐ[R] A := aeval θ
  change φ.toRingHom (core s d (fun a => X (.inl a)) (fun v => X (.inr v))) = _
  rw [core_map]
  have ha : (fun a : Atom s I => φ.toRingHom (X (.inl a))) = value w sel := by
    funext a
    simp [φ, θ]
  have hx : (fun v : I => φ.toRingHom (X (.inr v))) = x := by
    funext v
    simp [φ, θ]
  rw [ha, hx, core_value]

theorem generic_projection_of_readout {I R : Type} [Fintype I] [CommSemiring R]
    {s d : ℕ} {p : MvPolynomial I R}
    (h : ∃ (w : Weights I R) (o : Fin s),
      readout s d (w.transport (C : R →+* MvPolynomial I R)) X
        (fun t => if t = o then 1 else 0) = p) :
    ∃ θ : Atom s I ⊕ I → MvPolynomial I R,
      (∀ a, (∃ i : I, θ a = X i) ∨ ∃ c : R, θ a = C c) ∧
        aeval θ (genericPoly I R s d) = p := by
  classical
  obtain ⟨w, o, ho⟩ := h
  let u := w.transport (C : R →+* MvPolynomial I R)
  let sel : Fin s → MvPolynomial I R := fun t => if t = o then 1 else 0
  refine ⟨Sum.elim (value u sel) X, ?_, (generic_specializes s d u sel X).trans ho⟩
  rintro (a | i)
  · apply Or.inr
    cases a with
    | bias t => exact ⟨w.bias t, rfl⟩
    | input t v => exact ⟨w.input t v, rfl⟩
    | lin t i => exact ⟨w.lin t i, rfl⟩
    | quad t i j => exact ⟨w.quad t i j, rfl⟩
    | select t =>
      by_cases ht : t = o
      · exact ⟨1, by simp [value, sel, ht]⟩
      · exact ⟨0, by simp [value, sel, ht]⟩
  · exact Or.inl ⟨i, rfl⟩

end UniversalVerifier
```
