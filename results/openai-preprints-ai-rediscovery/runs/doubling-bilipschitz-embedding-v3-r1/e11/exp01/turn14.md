```lean
namespace DemandCuts

@[ext] structure RatEnd where
  side : Bool
  pos : Bool → ℚ
  rise : pos false < pos true

def RatEnd.push (f : ℚ → ℚ) (hf : StrictMono f) (v : RatEnd) : RatEnd :=
  ⟨v.side, fun i => f (v.pos i), hf v.rise⟩

def RatEnd.marks (w : RatEnd) : Finset ℚ := {w.pos false, w.pos true}

def RatEnd.evalAt {X : Type*} (F : Bool → ℕ → ℕ → X) (e : ℚ → ℕ) (w : RatEnd) : X :=
  F w.side (e (w.pos false)) (e (w.pos true))

def OrderFit (A : Finset ℚ) (e : ℚ → ℕ) (N : ℕ) : Prop :=
  (∀ a ∈ A, e a < N) ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → e a < e b

def HasWalk {V : Type*} (R : V → V → Prop) (x y : V) (n : ℕ) : Prop :=
  ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ ∀ i < n, R (v i) (v (i+1))

def fourMarks (x y u v : RatEnd) : Finset ℚ :=
  (x.marks ∪ y.marks) ∪ (u.marks ∪ v.marks)

def SmallAt {X : Type*} [PseudoMetricSpace X] (F : Bool → ℕ → ℕ → X)
    (e : ℚ → ℕ) (x y u v : RatEnd) : Prop :=
  dist (u.evalAt F e) (v.evalAt F e) < dist (x.evalAt F e) (y.evalAt F e) / 162

def OrderHomogeneous {X : Type*} [PseudoMetricSpace X] (F : Bool → ℕ → ℕ → X)
    (N : ℕ) : Prop :=
  ∀ (x y u v : RatEnd) (e e' : ℚ → ℕ),
    OrderFit (fourMarks x y u v) e N → OrderFit (fourMarks x y u v) e' N →
    SmallAt F e x y u v → SmallAt F e' x y u v

private theorem marks_push {f : ℚ → ℚ} (hf : StrictMono f) (v : RatEnd) {z : ℚ}
    (h : z ∈ v.marks) : f z ∈ (v.push f hf).marks := by
  simp only [RatEnd.marks, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Homogeneity of comparisons involving at most eight indices rules out
tiny chains on the extracted endpoint set. The walk bound and the order-orbit
shortening are explicit parameters, to link the independently checked blocks. -/
theorem homogeneous_no_chain {X : Type*} [PseudoMetricSpace X]
    (F : Bool → ℕ → ℕ → X) (N : ℕ) (hN : 324 ≤ N) (hom : OrderHomogeneous F N)
    (x y : RatEnd) (hne : x ≠ y)
    (shorten : ∀ R : RatEnd → RatEnd → Prop,
      (∀ (f : ℚ → ℚ) (hf : StrictMono f),
        (∀ b, f (x.pos b) = x.pos b) → (∀ b, f (y.pos b) = y.pos b) →
        ∀ u v, R u v → R (u.push f hf) (v.push f hf)) →
      (∃ n, HasWalk R x y n) → ∃ m < 162, HasWalk R x y m)
    (forbid : ∀ R : RatEnd → RatEnd → Prop,
      (∀ (A : Finset ℚ) (e : ℚ → ℕ), OrderFit A e 324 →
        x.marks ⊆ A → y.marks ⊆ A →
        ∀ u v : RatEnd, u.marks ⊆ A → v.marks ⊆ A → R u v →
          SmallAt F e x y u v) → ¬ ∃ m < 162, HasWalk R x y m)
    (A : Finset ℚ) (e : ℚ → ℕ) (he : OrderFit A e N)
    (hx : x.marks ⊆ A) (hy : y.marks ⊆ A) :
    ¬ ∃ n, HasWalk (fun u v =>
      u.marks ⊆ A ∧ v.marks ⊆ A ∧ SmallAt F e x y u v) x y n := by
  classical
  let R (u v : RatEnd) := ∀ g : ℚ → ℕ, OrderFit (fourMarks x y u v) g N →
    SmallAt F g x y u v
  have sub {u v : RatEnd} {B : Finset ℚ} (a : x.marks ⊆ B) (b : y.marks ⊆ B)
      (c : u.marks ⊆ B) (d : v.marks ⊆ B) : fourMarks x y u v ⊆ B :=
    Finset.union_subset (Finset.union_subset a b) (Finset.union_subset c d)
  have noShort := forbid R (by
    intro B g hB a b u v c d hR
    have H := sub a b c d
    exact hR g ⟨fun z hz => (hB.1 z (H hz)).trans_le hN,
      fun z hz t ht => hB.2 z (H hz) t (H ht)⟩)
  have invariant (f : ℚ → ℚ) (hf : StrictMono f)
      (fx : ∀ b, f (x.pos b) = x.pos b) (fy : ∀ b, f (y.pos b) = y.pos b)
      (u v : RatEnd) (hR : R u v) : R (u.push f hf) (v.push f hf) := by
    intro g hg
    have fixmark (w : RatEnd) (fw : ∀ b, f (w.pos b) = w.pos b)
        {z : ℚ} (hz : z ∈ w.marks) : f z = z := by
      simp only [RatEnd.marks, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact fw false
      · exact fw true
    have image {z : ℚ} (hz : z ∈ fourMarks x y u v) :
        f z ∈ fourMarks x y (u.push f hf) (v.push f hf) := by
      simp only [fourMarks, Finset.mem_union] at hz ⊢
      rcases hz with (h | h) | (h | h)
      · exact Or.inl (Or.inl ((fixmark x fx h).symm ▸ h))
      · exact Or.inl (Or.inr ((fixmark y fy h).symm ▸ h))
      · exact Or.inr (Or.inl (marks_push hf u h))
      · exact Or.inr (Or.inr (marks_push hf v h))
    have pulled : OrderFit (fourMarks x y u v) (g ∘ f) N :=
      ⟨fun z hz => hg.1 _ (image hz),
        fun z hz t ht hlt => hg.2 _ (image hz) _ (image ht) (hf hlt)⟩
    simpa only [SmallAt, RatEnd.evalAt, RatEnd.push, Function.comp_apply, fx, fy]
      using hR (g ∘ f) pulled
  rintro ⟨n, w, hw0, hwn, hw⟩
  apply noShort
  apply shorten R invariant
  refine ⟨n, w, hw0, hwn, ?_⟩
  intro i hi g hg
  obtain ⟨hu, hv, hstep⟩ := hw i hi
  have H := sub hx hy hu hv
  exact hom x y _ _ e g ⟨fun z hz => he.1 z (H hz),
    fun z hz t ht => he.2 z (H hz) t (H ht)⟩ hg hstep

end DemandCuts
```
