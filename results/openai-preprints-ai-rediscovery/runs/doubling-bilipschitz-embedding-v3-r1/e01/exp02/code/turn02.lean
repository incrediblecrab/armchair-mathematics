import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


theorem fourTree_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : Finset S, C.card ≤ b ^ m ∧
      ∀ y : S, dist y x < (2 : ℝ) ^ m * t → ∃ c ∈ C, dist y c < t := by
  classical
  induction m generalizing x with
  | zero =>
      refine ⟨{x}, by simp, ?_⟩
      intro y hy
      exact ⟨x, by simp, by simpa using hy⟩
  | succ m ih =>
      obtain ⟨C, hC, hcov⟩ := h x ((2 : ℝ) ^ (m + 1) * t) (by positivity)
      choose F hF hFc using ih
      refine ⟨C.biUnion F, ?_, ?_⟩
      · calc
          (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ C, b ^ m := Finset.sum_le_sum fun c _ => hF c
          _ = C.card * b ^ m := by simp
          _ ≤ b ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hC
      · intro y hy
        obtain ⟨c, hc, hyc⟩ := hcov y hy
        obtain ⟨d, hd, hyd⟩ := hFc c y (by rw [pow_succ] at hyc; linarith)
        exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, hyd⟩

theorem fourTree_pack {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    {ι : Type*} (p : ι → S) (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t)
    (hin : ∀ i, dist (p i) x < (2 : ℝ) ^ m * t)
    (hsep : ∀ i j, dist (p i) (p j) < 2 * t → i = j) :
    ∃ g : ι → Fin (b ^ m), Function.Injective g := by
  classical
  obtain ⟨C, hC, hcov⟩ := fourTree_cover h x m t ht
  choose c hc hd using fun i : ι => hcov (p i) (hin i)
  let g : ι → ↥C := fun i => ⟨c i, hc i⟩
  let e := Fintype.equivFin ↥C
  have hsize : Fintype.card ↥C ≤ b ^ m := by simpa using hC
  refine ⟨fun i => Fin.castLE hsize (e (g i)), ?_⟩
  intro i j hij
  have he : e (g i) = e (g j) := by
    apply Fin.ext
    exact congrArg (fun z : Fin (b ^ m) => z.val) hij
  have heq : c i = c j := congrArg Subtype.val (e.injective he)
  apply hsep i j
  calc
    dist (p i) (p j) ≤ dist (p i) (c i) + dist (c i) (p j) := dist_triangle _ _ _
    _ < 2 * t := by
      have hj : dist (c i) (p j) < t := by rw [heq, dist_comm]; exact hd j
      linarith [hd i]

def fourTreeChain {X : Type*} [PseudoMetricSpace X] (r : ℝ) : Setoid X where
  r x y := ∀ E : Setoid X, (∀ u v : X, dist u v < r → E.r u v) → E.r x y
  iseqv := {
    refl := fun x E _ => E.refl x
    symm := fun h E hE => E.symm (h E hE)
    trans := fun h₁ h₂ E hE => E.trans (h₁ E hE) (h₂ E hE) }

theorem fourTree_labels {S : Set RealL2} {b m : ℕ} (h : DoublingAtMost S b)
    {r A : ℝ} (hr : 0 < r) (hm : 8 * A < (2 : ℝ) ^ m)
    (hdiam : ∀ x y : S, (fourTreeChain (4 * r)).r x y → dist x y ≤ A * (4 * r)) :
    ∃ L : S → Fin (b ^ m),
      (∀ x y, (fourTreeChain r).r x y → L x = L y) ∧
      (∀ x y, (fourTreeChain (4 * r)).r x y → L x = L y → (fourTreeChain r).r x y) := by
  classical
  let R : Setoid S := fourTreeChain r
  let T : Setoid S := fourTreeChain (4 * r)
  have incl {x y : S} (hxy : R.r x y) : T.r x y := by
    intro E hE
    exact hxy E (fun u v huv => hE u v (by linarith))
  let par : Quotient R → Quotient T :=
    Quotient.lift (fun x : S => Quotient.mk T x) (fun _ _ hxy => Quotient.sound (incl hxy))
  have par_out (q : Quotient R) : Quotient.mk T q.out = par q := by
    change par (Quotient.mk R q.out) = par q
    rw [Quotient.out_eq]
  let F (p : Quotient T) := {q : Quotient R // par q = p}
  have localLabel (p : Quotient T) : ∃ f : F p → Fin (b ^ m), Function.Injective f := by
    apply fourTree_pack h (fun i : F p => i.val.out) p.out m (r / 2) (by linarith)
    · intro i
      have he : Quotient.mk T i.val.out = Quotient.mk T p.out :=
        (par_out _).trans (i.property.trans (Quotient.out_eq p).symm)
      have hd := hdiam _ _ (Quotient.exact he : T.r _ _)
      nlinarith [mul_lt_mul_of_pos_right hm hr]
    · intro i j hij
      apply Subtype.ext
      have hr' : dist i.val.out j.val.out < r := by linarith
      have he : R.r i.val.out j.val.out := fun E hE => hE _ _ hr'
      exact (Quotient.out_eq i.val).symm.trans ((Quotient.sound he).trans (Quotient.out_eq j.val))
  choose f hf using localLabel
  let L (q : Quotient R) := f (par q) ⟨q, rfl⟩
  have compat (p : Quotient T) (q : F p) : L q.val = f p q := by
    rcases q with ⟨q, hq⟩
    subst p
    rfl
  refine ⟨fun x => L (Quotient.mk R x), fun _ _ hxy => congrArg L (Quotient.sound hxy), ?_⟩
  intro x y hxy hL
  let i := Quotient.mk R x
  let j := Quotient.mk R y
  have hp : par j = par i := (Quotient.sound (s := T) hxy).symm
  let j' : F (par i) := ⟨j, hp⟩
  have eqf : f (par i) ⟨i, rfl⟩ = f (par i) j' := hL.trans (compat _ j')
  exact Quotient.exact (congrArg Subtype.val (hf _ eqf))



end Problem
