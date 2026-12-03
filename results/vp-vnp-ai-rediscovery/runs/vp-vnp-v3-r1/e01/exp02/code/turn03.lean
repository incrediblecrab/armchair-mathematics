import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


open scoped BigOperators

namespace HPWitness
noncomputable section

variable {I A : Type*}

def bit [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

def HotAt (b : I → Bool) (j : I) : Prop :=
  b j = true ∧ ∀ k, k ≠ j → b k = false

theorem unique_iff_hot (b : I → Bool) :
    (∃! j, b j = true) ↔ ∃ j, HotAt b j := by
  constructor
  · rintro ⟨j, hj, hu⟩
    refine ⟨j, hj, fun k hkj => ?_⟩
    cases hk : b k with
    | false => rfl
    | true => exact (hkj (hu k hk)).elim
  · rintro ⟨j, hj, ho⟩
    refine ⟨j, hj, ?_⟩
    intro k hk
    by_contra hkj
    simpa [hk] using ho k hkj

section
variable [Fintype I] [DecidableEq I] [CommRing A]

def term (z : I → A) (j : I) : A :=
  z j * ∏ k ∈ Finset.univ.erase j, (1 - z k)

def hot (z : I → A) : A := ∑ j, term z j

theorem term_on {b : I → Bool} {j : I} (h : HotAt b j) :
    term (fun k => bit (A := A) (b k)) j = 1 := by
  have hp : (∏ k ∈ Finset.univ.erase j, (1 - bit (A := A) (b k))) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp [bit, h.2 k (Finset.mem_erase.mp hk).1]
  unfold term
  rw [hp]
  simp [bit, h.1]

theorem term_off {b : I → Bool} {j : I} (h : ¬ HotAt b j) :
    term (fun k => bit (A := A) (b k)) j = 0 := by
  classical
  by_cases hj : b j = true
  · by_cases hs : ∀ k, k ≠ j → b k = false
    · exact (h ⟨hj, hs⟩).elim
    push Not at hs
    obtain ⟨k, hkj, hk⟩ := hs
    have hkt : b k = true := by cases hb : b k <;> simp_all
    have hp : (∏ t ∈ Finset.univ.erase j, (1 - bit (A := A) (b t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        (by simp [bit, hkt])
    unfold term
    rw [hp, mul_zero]
  · simp [term, bit, hj]

theorem hot_on (b : I → Bool) (hu : ∃! j, b j = true) :
    hot (fun k => bit (A := A) (b k)) = 1 := by
  obtain ⟨j, h⟩ := (unique_iff_hot b).mp hu
  unfold hot
  rw [Finset.sum_eq_single j]
  · exact term_on h
  · intro k _ hkj
    apply term_off
    intro hk
    simpa [hk.1] using h.2 k hkj
  · simp

theorem hot_off (b : I → Bool) (hu : ¬ ∃! j, b j = true) :
    hot (fun k => bit (A := A) (b k)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact term_off (fun h => hu ((unique_iff_hot b).mpr ⟨j, h⟩))

end

def Good (b : I × I → Bool) : Prop :=
  (∀ i, ∃! v, b (i, v) = true) ∧ (∀ v, ∃! i, b (i, v) = true)

section
variable [DecidableEq I]

def mat (σ : Equiv.Perm I) (p : I × I) : Bool := decide (σ p.1 = p.2)

theorem mat_injective : Function.Injective (mat (I := I)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : mat σ (i, σ i) = true := by simp [mat]
  rw [h] at hi
  exact (of_decide_eq_true hi : τ i = σ i).symm

theorem good_mat (σ : Equiv.Perm I) : Good (mat σ) := by
  constructor
  · intro i
    refine ⟨σ i, by simp [mat], ?_⟩
    intro v hv
    exact (of_decide_eq_true hv : σ i = v).symm
  · intro v
    refine ⟨σ.symm v, by simp [mat], ?_⟩
    intro i hi
    apply σ.injective
    simpa using (of_decide_eq_true hi : σ i = v)

theorem good_iff (b : I × I → Bool) : Good b ↔ ∃ σ, b = mat σ := by
  classical
  constructor
  · rintro ⟨hr, hc⟩
    let f (i : I) : I := (hr i).exists.choose
    have hf (i : I) : b (i, f i) = true := (hr i).exists.choose_spec
    have hu {i v : I} (h : b (i, v) = true) : v = f i := (hr i).unique h (hf i)
    have bij : Function.Bijective f := by
      constructor
      · intro i j hij
        exact (hc (f j)).unique (hij ▸ hf i) (hf j)
      · intro v
        obtain ⟨i, hi⟩ := (hc v).exists
        exact ⟨i, (hu hi).symm⟩
    refine ⟨Equiv.ofBijective f bij, ?_⟩
    funext p
    obtain ⟨i, v⟩ := p
    change b (i, v) = decide (f i = v)
    by_cases hv : f i = v
    · subst v
      simpa using hf i
    · have hb : b (i, v) = false := by
        cases h : b (i, v) with
        | false => rfl
        | true => exact (hv (hu h).symm).elim
      simp [hv, hb]
  · rintro ⟨σ, rfl⟩
    exact good_mat σ

variable [Fintype I]

def edge [CommSemiring A] (y x : I × I → A) (i j : I) : A :=
  ∑ u, ∑ v, y (i, u) * x (u, v) * y (j, v)

theorem edge_mat [CommSemiring A] (σ : Equiv.Perm I) (x : I × I → A) (i j : I) :
    edge (fun p => bit (mat σ p)) x i j = x (σ i, σ j) := by
  unfold edge
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (σ j)]
    · simp [mat, bit]
    · intro v _ hv
      simp [mat, bit, Ne.symm hv]
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [mat, bit, Ne.symm hu]
  · simp

theorem sum_supported [AddCommMonoid A]
    (G : (I × I → Bool) → A) (w : Equiv.Perm I → A)
    (hon : ∀ σ, G (mat σ) = w σ) (hoff : ∀ b, ¬ Good b → G b = 0) :
    (∑ b, G b) = ∑ σ, w σ := by
  classical
  calc
    (∑ b, G b) = ∑ b, ∑ σ : Equiv.Perm I, if b = mat σ then w σ else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hg : Good b
      · obtain ⟨σ, rfl⟩ := (good_iff b).mp hg
        simpa [(mat_injective (I := I)).eq_iff] using hon σ
      · have hb : ∀ σ : Equiv.Perm I, b ≠ mat σ := by
          rintro σ rfl
          exact hg (good_mat σ)
        simp [hoff b hg, hb]
    _ = ∑ σ, w σ := by
      rw [Finset.sum_comm]
      simp

end

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev Cell (n : ℕ) := Vertex n × Vertex n
abbrev slots (n : ℕ) := (n + 1) * (n + 1)

def verify [CommRing A] {n : ℕ} (x y : Cell n → A) : A :=
  ((∏ i : Vertex n, hot (fun v => y (i, v))) *
   (∏ v : Vertex n, hot (fun i => y (i, v)))) *
   ∏ i : Fin n, edge y x i.castSucc i.succ

theorem verify_perm [CommRing A] {n : ℕ} (σ : Equiv.Perm (Vertex n)) (x : Cell n → A) :
    verify x (fun p => bit (mat σ p)) = ∏ i : Fin n, x (σ i.castSucc, σ i.succ) := by
  have hr (i : Vertex n) : hot (fun v => bit (A := A) (mat σ (i, v))) = 1 :=
    hot_on _ ((good_mat σ).1 i)
  have hc (v : Vertex n) : hot (fun i => bit (A := A) (mat σ (i, v))) = 1 :=
    hot_on _ ((good_mat σ).2 v)
  simp [verify, hr, hc, edge_mat]

theorem verify_off [CommRing A] {n : ℕ} (x : Cell n → A) (b : Cell n → Bool)
    (hb : ¬ Good b) : verify x (fun p => bit (b p)) = 0 := by
  by_cases hr : ∀ i, ∃! v, b (i, v) = true
  · have hc : ¬ ∀ v, ∃! i, b (i, v) = true := fun hc => hb ⟨hr, hc⟩
    obtain ⟨v, hv⟩ := not_forall.mp hc
    have hz : (∏ w : Vertex n, hot (fun i => bit (A := A) (b (i, w)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hot_off _ hv)
    simp [verify, hz]
  · obtain ⟨i, hi⟩ := not_forall.mp hr
    have hz : (∏ j : Vertex n, hot (fun v => bit (A := A) (b (j, v)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hot_off _ hi)
    simp [verify, hz]

def assignments (n : ℕ) : (Fin (slots n) → Bool) ≃ (Cell n → Bool) where
  toFun e p := e (finProdFinEquiv p)
  invFun b k := b (finProdFinEquiv.symm k)
  left_inv e := by funext k; simp
  right_inv b := by funext p; simp

def verifier (F : Type) [Field F] (n : ℕ) : MvPolynomial (Cell n ⊕ Fin (slots n)) F :=
  verify (n := n) (fun p => X (Sum.inl p)) (fun p => X (Sum.inr (finProdFinEquiv p)))

def path (F : Type) [Field F] (n : ℕ) : MvPolynomial (Cell n) F :=
  ∑ σ : Equiv.Perm (Vertex n), ∏ i : Fin n, X (σ i.castSucc, σ i.succ)

theorem eval_verifier (F : Type) [Field F] (n : ℕ) (e : Fin (slots n) → Bool) :
    aeval (Sum.elim (X : Cell n → MvPolynomial (Cell n) F)
      (fun i => if e i then 1 else 0)) (verifier F n) =
    verify (X : Cell n → MvPolynomial (Cell n) F) (fun p => bit (assignments n e p)) := by
  simp [verifier, verify, hot, term, edge, assignments, bit, map_sum, map_prod]

theorem path_witness (F : Type) [Field F] (n : ℕ) :
    path F n = ∑ e : Fin (slots n) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (verifier F n) := by
  classical
  let G (b : Cell n → Bool) :=
    verify (X : Cell n → MvPolynomial (Cell n) F) (fun p => bit (b p))
  unfold path
  symm
  calc
    _ = ∑ e : Fin (slots n) → Bool, G (assignments n e) :=
      Finset.sum_congr rfl (fun e _ => eval_verifier F n e)
    _ = ∑ b : Cell n → Bool, G b := (assignments n).sum_comp G
    _ = _ := sum_supported G _ (fun σ => verify_perm σ _) (fun b hb => verify_off _ b hb)

end
end HPWitness



end Problem
