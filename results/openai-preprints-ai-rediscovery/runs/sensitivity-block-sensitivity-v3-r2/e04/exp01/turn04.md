```lean
open scoped BigOperators

structure ScCubes {J : Type} (T : Type) (g : (J → Bool) → Bool) (v : Bool) where
  fixed : T → Finset J
  val : T → J → Bool
  cover : ∀ z, g z = v ↔ ∃ t, ∀ j ∈ fixed t, z j = val t j
  separated : ∀ t s, t ≠ s →
    2 ≤ ((fixed t ∩ fixed s).filter fun j => val t j ≠ val s j).card

def ScReach {J : Type} (u : J → Bool) (V : Finset J) (z : J → Bool) : Prop :=
  ∀ j, j ∉ V → z j = u j

theorem sc_cube_boundary {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (t : T) (z : J → Bool)
    (hz : ∀ j ∈ c.fixed t, z j = c.val t j) (i : J) (hi : i ∈ c.fixed t) :
    g (flip z {i}) ≠ v := by
  classical
  intro he
  obtain ⟨s, hs⟩ := (c.cover _).mp he
  by_cases h : t = s
  · subst s
    have hh := hs i hi
    have hn : !(z i) = z i := by simpa [flip, ← hz i hi] using hh
    cases hv : z i <;> simp [hv] at hn
  · have hsub :
        ((c.fixed t ∩ c.fixed s).filter fun j => c.val t j ≠ c.val s j) ⊆ {i} := by
      intro j hj
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjt, hjs⟩ := Finset.mem_inter.mp hm
      by_cases hji : j = i
      · simpa using hji
      · have hh : z j = c.val s j := by simpa [flip, hji] using hs j hjs
        exact False.elim (hne ((hz j hjt).symm.trans hh))
    have hle := Finset.card_le_card hsub
    have hge := c.separated t s h
    simp only [Finset.card_singleton] at hle
    omega

theorem sc_cube_budget {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (u : J → Bool) (V : Finset J)
    (w : J → Bool → ℕ) (p : Bool → ℕ)
    (budget : ∀ z, ScReach u V z → ∀ A : Finset J,
      (∀ j ∈ A, g (flip z {j}) ≠ g z) → (∑ j ∈ A, w j (z j)) ≤ p (g z))
    (t : T) (z : J → Bool) (hz : ScReach u V z)
    (ht : ∀ j ∈ c.fixed t, z j = c.val t j) :
    (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) ≤ p v ∧
      ∀ i ∈ c.fixed t ∩ V, w i (!(c.val t i)) ≤ p (!v) := by
  classical
  let r : J → Bool := fun j => if j ∈ c.fixed t then c.val t j else u j
  have hr (j : J) (hj : j ∈ c.fixed t) : r j = c.val t j := by simp [r, hj]
  have hrV : ScReach u V r := by
    intro j hj
    by_cases hf : j ∈ c.fixed t
    · exact (hr j hf).trans ((ht j hf).symm.trans (hz j hj))
    · simp [r, hf]
  have hgr : g r = v := (c.cover r).mpr ⟨t, hr⟩
  have hdir (i : J) (hi : i ∈ c.fixed t) : g (flip r {i}) ≠ g r := by
    rw [hgr]
    exact sc_cube_boundary c t r hr i hi
  constructor
  · calc
      (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) =
          ∑ j ∈ c.fixed t ∩ V, w j (r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hr j (Finset.mem_inter.mp hj).1]
      _ ≤ p (g r) := budget r hrV _ fun i hi => hdir i (Finset.mem_inter.mp hi).1
      _ = p v := congrArg p hgr
  · intro i hi
    obtain ⟨hif, hiV⟩ := Finset.mem_inter.mp hi
    have hy : ScReach u V (flip r {i}) := by
      intro j hj
      have hji : j ≠ i := fun e => hj (e ▸ hiV)
      simpa [flip, hji] using hrV j hj
    have hback : flip (flip r {i}) {i} = r := by
      funext j
      by_cases h : j = i <;> simp [flip, h]
    have hn := sc_cube_boundary c t r hr i hif
    have hval : g (flip r {i}) = !v := by
      revert hn
      cases g (flip r {i}) <;> cases v <;> decide
    have hb := budget (flip r {i}) hy {i} (by
      intro j hj
      obtain rfl : j = i := Finset.mem_singleton.mp hj
      rw [hback]
      exact (hdir i hif).symm)
    simpa [flip, hr i hif, hval] using hb
```
