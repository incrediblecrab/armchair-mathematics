```lean
namespace DemandTest

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def lengths : List (X × X) → ℝ
  | [] => 0
  | p :: t => dist p.1 p.2 + lengths t

noncomputable def gaps (x : X) (t : List (X × X)) (y : X) : ℝ :=
  match t with
  | [] => dist x y
  | p :: s => dist x p.1 + gaps p.2 s y

def Potential (A : Set (X × X)) (c : ℝ) (f : X → ℝ) : Prop :=
  (∀ x y, f y ≤ f x + dist x y) ∧
  ∀ p ∈ A, f p.2 ≤ f p.1 - c * dist p.1 p.2

def costs (A : Set (X × X)) (c : ℝ) (x y : X) : Set ℝ :=
  {w | ∃ t : List (X × X), (∀ p ∈ t, p ∈ A) ∧ w = gaps x t y - c * lengths t}

noncomputable def shortest (A : Set (X × X)) (c : ℝ) (x y : X) : ℝ :=
  sInf (costs A c x y)

theorem direct_mem (A : Set (X × X)) (c : ℝ) (x y : X) :
    dist x y ∈ costs A c x y :=
  ⟨[], by simp, by simp [gaps, lengths]⟩

theorem walk_bound {A : Set (X × X)} {c : ℝ} {f : X → ℝ}
    (hf : Potential A c f) (x y : X) (t : List (X × X))
    (ht : ∀ p ∈ t, p ∈ A) :
    f y ≤ f x + gaps x t y - c * lengths t := by
  induction t generalizing x with
  | nil => simpa [gaps, lengths] using hf.1 x y
  | cons p t ih =>
    have h₁ := hf.1 x p.1
    have h₂ := hf.2 p (ht p (by simp))
    have h₃ := ih p.2 (fun q hq => ht q (List.mem_cons_of_mem _ hq))
    simp only [gaps, lengths, mul_add]
    linarith

theorem gaps_end (s y z : X) (t : List (X × X)) :
    gaps s t z ≤ gaps s t y + dist y z := by
  induction t generalizing s with
  | nil => exact dist_triangle s y z
  | cons p t ih =>
    simp only [gaps]
    linarith [ih p.2]

theorem gaps_snoc (s z : X) (p : X × X) (t : List (X × X)) :
    gaps s (t ++ [p]) z = gaps s t p.1 + dist p.2 z := by
  induction t generalizing s with
  | nil => simp [gaps]
  | cons q t ih => simp [gaps, ih, add_assoc]

theorem lengths_snoc (p : X × X) (t : List (X × X)) :
    lengths (t ++ [p]) = lengths t + dist p.1 p.2 := by
  induction t with
  | nil => simp [lengths]
  | cons q t ih => simp [lengths, ih, add_assoc]

def NoNeg (A : Set (X × X)) (c : ℝ) : Prop :=
  ∀ x w, w ∈ costs A c x x → 0 ≤ w

theorem costs_bdd {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s y : X) :
    BddBelow (costs A c s y) := by
  refine ⟨-dist y s, ?_⟩
  rintro w ⟨t, ht, rfl⟩
  have hn := h s _ ⟨t, ht, rfl⟩
  linarith [gaps_end s y s t]

theorem shortest_step {A : Set (X × X)} {c : ℝ} (h : NoNeg A c)
    (s x y : X) (a : ℝ)
    (ha : ∀ w ∈ costs A c s x, ∃ z ∈ costs A c s y, z ≤ w + a) :
    shortest A c s y ≤ shortest A c s x + a := by
  apply sub_le_iff_le_add.mp
  apply le_csInf ⟨_, direct_mem A c s x⟩
  intro w hw
  obtain ⟨z, hz, hz'⟩ := ha w hw
  have H := csInf_le (costs_bdd h s y) hz
  change shortest A c s y ≤ z at H
  linarith

theorem shortest_potential {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s : X) :
    Potential A c (shortest A c s) := by
  constructor
  · intro x y
    apply shortest_step h
    rintro w ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by linarith [gaps_end s x y t]⟩
  · intro p hp
    rw [sub_eq_add_neg]
    apply shortest_step h
    rintro w ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t ++ [p], ?_, rfl⟩, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ht q hq
      · have : q = p := by simpa using hq
        exact this ▸ hp
    · rw [gaps_snoc, lengths_snoc, dist_self]
      linarith only [mul_add c (lengths t) (dist p.1 p.2)]

theorem noNeg_iff (A : Set (X × X)) (c : ℝ) :
    NoNeg A c ↔ ∃ f, Potential A c f := by
  constructor
  · intro h
    by_cases hn : Nonempty X
    · exact ⟨_, shortest_potential h hn.some⟩
    · exact ⟨fun _ => 0, fun x => (hn ⟨x⟩).elim, fun p => (hn ⟨p.1⟩).elim⟩
  · rintro ⟨f, hf⟩ x w ⟨t, ht, rfl⟩
    linarith [walk_bound hf x x t ht]

theorem shortest_self {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s : X) :
    shortest A c s s = 0 := by
  apply le_antisymm
  · simpa [shortest] using csInf_le (costs_bdd h s s) (direct_mem A c s s)
  · exact le_csInf ⟨_, direct_mem A c s s⟩ (h s)

theorem accept_iff {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (p : X × X) :
    NoNeg (insert p A) c ↔ c * dist p.1 p.2 ≤ shortest A c p.2 p.1 := by
  rw [noNeg_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hold : Potential A c f :=
      ⟨hf.1, fun q hq => hf.2 q (Set.mem_insert_of_mem _ hq)⟩
    have hp := hf.2 p (Set.mem_insert ..)
    apply le_csInf ⟨_, direct_mem A c p.2 p.1⟩
    rintro w ⟨t, ht, rfl⟩
    linarith [walk_bound hold p.2 p.1 t ht]
  · intro hp
    have hold := shortest_potential h p.2
    refine ⟨_, hold.1, ?_⟩
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · rw [shortest_self h]
      linarith
    · exact hold.2 _ hq

def threeGenWalk : List (ℝ × ℝ) :=
  [(28, 0), (0, 4), (4, 5), (10, 11), (24, 28)]

theorem threeGen_negative :
    ¬ ∃ f, Potential {p | p ∈ threeGenWalk} (1/2) f := by
  rw [← noNeg_iff]
  intro h
  have hn := h 28 _ ⟨threeGenWalk, fun _ hp => hp, rfl⟩
  norm_num [threeGenWalk, gaps, lengths, Real.dist_eq] at hn

end DemandTest
```
