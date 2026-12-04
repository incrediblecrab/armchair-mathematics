```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem tr_assoc {d : ℕ} (x a b : Cube d) : tr x (tr a b) = tr (tr x a) b := by
  funext j
  change Bool.xor (x j) (Bool.xor (a j) (b j)) = Bool.xor (Bool.xor (x j) (a j)) (b j)
  cases x j <;> cases a j <;> cases b j <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

def tripleCell {d : ℕ} (g : Cube d → Bool) (t w z : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun y => g y = g z ∧ g (tr y t) = g (tr z t) ∧
    g (tr y w) = g (tr z w)

theorem three_test_exit_gap {d b : ℕ} (g : Cube d → Bool) (t w : Cube d)
    (hcell : ∀ u z, b ≤ (tripleCell g t u z).card)
    (he : (exits (rising g t) w).Nonempty) : b ≤ (exits (rising g t) w).card := by
  classical
  obtain ⟨z, hz⟩ := he
  obtain ⟨hzA, hzw⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, hz₀, hz₁⟩ := Finset.mem_filter.mp hzA
  have hm (u y : Cube d) (hy : y ∈ tripleCell g t u z) : y ∈ rising g t := by
    obtain ⟨_, h₀, h₁, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀.trans hz₀, h₁.trans hz₁⟩
  by_cases hw : g (tr z w) = false
  · have hnot : g (tr (tr z w) t) ≠ true :=
      fun h => hzw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩)
    apply (hcell (tr w t) z).trans (Finset.card_le_card ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨hm _ _ hy, ?_⟩
    intro hyw
    have hh := (Finset.mem_filter.mp hy).2.2.2
    rw [tr_assoc, tr_assoc] at hh
    exact hnot (hh.symm.trans (Finset.mem_filter.mp hyw).2.2)
  · apply (hcell w z).trans (Finset.card_le_card ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨hm _ _ hy, ?_⟩
    intro hyw
    exact hw ((Finset.mem_filter.mp hy).2.2.2.symm.trans (Finset.mem_filter.mp hyw).2.1)

def walk {d : ℕ} {I : Type} (v : I → Cube d) : Cube d → List I → Cube d
  | z, [] => z
  | z, i :: tail => walk v (tr z (v i)) tail

theorem escaping_label {d : ℕ} {I : Type} (A : Finset (Cube d)) (v : I → Cube d)
    (z : Cube d) (r : List I) (hz : z ∈ A) (hout : walk v z r ∉ A) :
    ∃ i ∈ r, (exits A (v i)).Nonempty := by
  induction r generalizing z with
  | nil => exact False.elim (hout hz)
  | cons i tail ih =>
    by_cases h : tr z (v i) ∈ A
    · obtain ⟨k, hk, he⟩ := ih (tr z (v i)) h hout
      exact ⟨k, List.mem_cons_of_mem _ hk, he⟩
    · exact ⟨i, List.mem_cons_self, z, Finset.mem_filter.mpr ⟨hz, h⟩⟩

theorem packing_le_nonperiods {d : ℕ} {I J : Type}
    (T : Finset I) (v : I → Cube d) (rows : Finset J) (r : J → List I)
    (hin : ∀ j ∈ rows, ∀ i ∈ r j, i ∈ T)
    (hd : ∀ j ∈ rows, ∀ k ∈ rows, ∀ i ∈ r j, i ∈ r k → j = k)
    (A : Finset (Cube d)) (z : Cube d) (hz : z ∈ A)
    (hout : ∀ j ∈ rows, walk v z (r j) ∉ A) :
    rows.card ≤ (T.filter fun i => (exits A (v i)).Nonempty).card := by
  classical
  let B := T.filter fun i => (exits A (v i)).Nonempty
  have hh (j : ↥rows) := escaping_label A v z (r j.val) hz (hout j.val j.property)
  choose c hc he using hh
  let F : ↥rows → ↥B := fun j =>
    ⟨c j, Finset.mem_filter.mpr ⟨hin j.val j.property _ (hc j), he j⟩⟩
  have hF : Function.Injective F := by
    intro j k hjk
    have e : c j = c k := congrArg Subtype.val hjk
    exact Subtype.ext (hd _ j.property _ k.property _ (hc j) (e ▸ hc k))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem singleton_rising_budget {d b s : ℕ} {I J : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I)
    (rows : Finset J) (r : J → List I)
    (hin : ∀ k ∈ rows, ∀ i ∈ r k, i ∈ T)
    (hd : ∀ k ∈ rows, ∀ l ∈ rows, ∀ i ∈ r k, i ∈ r l → k = l)
    (z : Cube d) (hz : z ∈ rising g (v j))
    (hacc : ∀ k ∈ rows, g (walk v z (r k)) = true)
    (hcell : ∀ u x, b ≤ (tripleCell g (v j) u x).card)
    (hbudget : (∑ i ∈ T.erase j, (exits (rising g (v j)) (v i)).card) ≤
      (rising g (v j)).card * s) :
    (rows.card - 1) * b ≤ (rising g (v j)).card * s := by
  classical
  let A := rising g (v j)
  let E := fun i => exits A (v i)
  let B := T.filter fun i => (E i).Nonempty
  have hp : rows.card ≤ B.card :=
    packing_le_nonperiods T v rows r hin hd A z hz (by
      intro k hk hm
      have hh := (Finset.mem_filter.mp (show walk v z (r k) ∈ rising g (v j) from hm)).2.1
      rw [hacc k hk] at hh
      contradiction)
  have he : rows.card - 1 ≤ (B.erase j).card := by
    by_cases hj : j ∈ B
    · rw [Finset.card_erase_of_mem hj]
      omega
    · rw [Finset.erase_eq_of_notMem hj]
      omega
  calc
    _ ≤ (B.erase j).card * b := Nat.mul_le_mul_right _ he
    _ = ∑ _i ∈ B.erase j, b := by simp
    _ ≤ ∑ i ∈ B.erase j, (E i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact three_test_exit_gap g (v j) (v i) hcell
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    _ ≤ ∑ i ∈ T.erase j, (E i).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hb).1⟩
      · intros
        omega
    _ ≤ _ := hbudget

end SyndromePacking
```
