```lean
namespace ClusterReduction

variable {X : Type*} [MetricSpace X] [DecidableEq X]

-- The witness d is an upper bound on the diameter. For a nonempty finite
-- cluster this is equivalent to using the diameter itself.
def Isolated (K : ℝ) (S A : Finset X) : Prop :=
  A ⊆ S ∧ ∃ d : ℝ,
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) ∧
    ∀ x ∈ A, ∀ y ∈ S, y ∉ A → K * d ≤ dist x y

def Child (S A : Finset X) : Prop :=
  Isolated 4 S A ∧ A ≠ S ∧
    ∀ B, Isolated 4 S B → B ≠ S → A ⊆ B → B ⊆ A

theorem laminar {S A B : Finset X} (ha : Isolated 4 S A)
    (hb : Isolated 4 S B) {z : X} (hza : z ∈ A) (hzb : z ∈ B) :
    A ⊆ B ∨ B ⊆ A := by
  classical
  by_cases hab : A ⊆ B
  · exact Or.inl hab
  right
  by_contra hba
  obtain ⟨x, hxa, hxb⟩ : ∃ x ∈ A, x ∉ B := by
    by_contra! h
    exact hab (fun i hi => h i hi)
  obtain ⟨y, hyb, hya⟩ : ∃ y ∈ B, y ∉ A := by
    by_contra! h
    exact hba (fun i hi => h i hi)
  obtain ⟨has, a, ad, ag⟩ := ha
  obtain ⟨hbs, b, bd, bg⟩ := hb
  have pos : 0 < dist z x := dist_pos.mpr (by
    intro he
    exact hxb (he ▸ hzb))
  linarith [ad z hza x hxa, bd z hzb y hyb,
    ag z hza y (hbs hyb) hya, bg z hzb x (has hxa) hxb]

theorem children_eq {S A B : Finset X} (ha : Child S A) (hb : Child S B)
    {z : X} (hza : z ∈ A) (hzb : z ∈ B) : A = B := by
  rcases laminar ha.1 hb.1 hza hzb with hab | hba
  · exact le_antisymm hab (ha.2.2 B hb.1 hb.2.1 hab)
  · exact le_antisymm (hb.2.2 A ha.1 ha.2.1 hba) hba

theorem extend_child {S A : Finset X} (ha : Isolated 4 S A) (hne : A ≠ S) :
    ∃ B, Child S B ∧ A ⊆ B := by
  classical
  by_cases hm : ∀ B, Isolated 4 S B → B ≠ S → A ⊆ B → B ⊆ A
  · exact ⟨A, ⟨ha, hne, hm⟩, le_rfl⟩
  push_neg at hm
  obtain ⟨B, hb, hbs, hab, hba⟩ := hm
  have hlt : A.card < B.card := Finset.card_lt_card (lt_of_le_not_ge hab hba)
  have hle : B.card ≤ S.card := Finset.card_le_card hb.1
  obtain ⟨C, hc, hbc⟩ := extend_child hb hbs
  exact ⟨C, hc, fun _ hi => hbc (hab hi)⟩
termination_by S.card - A.card
decreasing_by omega

theorem singleton_isolated {S : Finset X} {x : X} (hx : x ∈ S) :
    Isolated 4 S {x} := by
  refine ⟨by simpa using hx, 0, ?_, ?_⟩
  · simp
  · simpa using (fun (y : X) (_ : y ∈ S) (_ : y ≠ x) => dist_nonneg (x := x) (y := y))

structure Partition (S : Finset X) where
  cell : X → Finset X
  rep : X → X
  maximal : ∀ x ∈ S, Child S (cell x)
  own : ∀ x ∈ S, x ∈ cell x
  marked : ∀ x ∈ S, rep x ∈ cell x
  same : ∀ x ∈ S, ∀ y ∈ cell x, rep y = rep x

theorem exists_partition {S : Finset X} (hs : 1 < S.card) : Nonempty (Partition S) := by
  classical
  have ex (x : X) : ∃ C : Finset X, x ∈ S → Child S C ∧ x ∈ C := by
    by_cases hx : x ∈ S
    · have hne : ({x} : Finset X) ≠ S := by
        intro he
        rw [← he] at hs
        simp at hs
      obtain ⟨C, hc, hsub⟩ := extend_child (singleton_isolated hx) hne
      exact ⟨C, fun _ => ⟨hc, hsub (Finset.mem_singleton_self x)⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose c hc using ex
  let mark (C : Finset X) (h : C.Nonempty) : X := Classical.choose h
  let p (x : X) := if h : (c x).Nonempty then mark (c x) h else x
  have pm (x : X) (hx : x ∈ S) : p x ∈ c x := by
    have h : (c x).Nonempty := ⟨x, (hc x hx).2⟩
    simpa [p, h, mark] using Classical.choose_spec h
  refine ⟨⟨c, p, fun x hx => (hc x hx).1, fun x hx => (hc x hx).2, pm, ?_⟩⟩
  intro x hx y hy
  have hys := (hc x hx).1.1.1 hy
  have he := children_eq (hc y hys).1 (hc x hx).1 (hc y hys).2 hy
  have h : (c x).Nonempty := ⟨y, hy⟩
  simp [p, he, h]

def Partition.Q {S : Finset X} (p : Partition S) : Finset X := S.image p.rep

theorem Partition.rep_mem_Q {S : Finset X} (p : Partition S) {x : X}
    (hx : x ∈ S) : p.rep x ∈ p.Q := Finset.mem_image_of_mem _ hx

theorem Partition.Q_subset {S : Finset X} (p : Partition S) : p.Q ⊆ S := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact (p.maximal x hx).1.1 (p.marked x hx)

theorem Partition.fixed {S : Finset X} (p : Partition S) {i : X}
    (hi : i ∈ p.Q) : p.rep i = i := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact p.same x hx _ (p.marked x hx)

theorem Partition.leg {S : Finset X} (p : Partition S) {x j : X}
    (hx : x ∈ S) (hj : j ∈ p.Q) (hne : p.rep x ≠ j) :
    4 * dist x (p.rep x) ≤ dist (p.rep x) j := by
  obtain ⟨_, d, hd, hg⟩ := (p.maximal x hx).1
  have out : j ∉ p.cell x := fun h =>
    hne ((p.same x hx j h).symm.trans (p.fixed hj))
  linarith [hd x (p.own x hx) _ (p.marked x hx),
    hg _ (p.marked x hx) j (p.Q_subset hj) out]

end ClusterReduction
```
