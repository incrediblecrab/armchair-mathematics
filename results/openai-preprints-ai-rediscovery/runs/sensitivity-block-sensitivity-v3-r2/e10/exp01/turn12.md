```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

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

theorem exit_row_charge {d : ℕ} {I J : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (j : I) (A : Finset (Cube d))
    (rows : Finset J) (r : J → List I)
    (hin : ∀ k ∈ rows, ∀ i ∈ r k, i ∈ T)
    (hd : ∀ k ∈ rows, ∀ l ∈ rows, ∀ i ∈ r k, i ∈ r l → k = l)
    (z : Cube d) (hz : z ∈ A) (b s : ℕ)
    (hgap : ∀ i ∈ T.erase j, (exits A (v i)).Nonempty → b ≤ (exits A (v i)).card)
    (hbudget : (∑ i ∈ T.erase j, (exits A (v i)).card) ≤ A.card * s) :
    (rows.card - 1 - (rows.filter fun k => walk v z (r k) ∈ A).card)*b ≤ A.card*s := by
  classical
  let G := rows.filter fun k => walk v z (r k) ∉ A
  let M := rows.filter fun k => walk v z (r k) ∈ A
  let E := fun i => exits A (v i)
  let B := T.filter fun i => (E i).Nonempty
  have hdis : Disjoint G M := by
    exact Finset.disjoint_left.mpr fun k hk hm =>
      (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hm).2
  have hun : G ∪ M = rows := by
    ext k
    by_cases h : walk v z (r k) ∈ A <;> simp [G, M, h]
  have hcards : G.card + M.card = rows.card := by
    rw [← Finset.card_union_of_disjoint hdis, hun]
  have hh (k : ↥G) := escaping_label A v z (r k.val) hz (Finset.mem_filter.mp k.property).2
  choose c hc he using hh
  let F : ↥G → ↥B := fun k =>
    ⟨c k, Finset.mem_filter.mpr ⟨hin k.val (Finset.mem_filter.mp k.property).1 _ (hc k), he k⟩⟩
  have hF : Function.Injective F := by
    intro k l h
    have e : c k = c l := congrArg Subtype.val h
    exact Subtype.ext (hd _ (Finset.mem_filter.mp k.property).1
      _ (Finset.mem_filter.mp l.property).1 _ (hc k) (e ▸ hc l))
  have hp : G.card ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF
  have hsize : rows.card - 1 - M.card ≤ (B.erase j).card := by
    by_cases hj : j ∈ B
    · rw [Finset.card_erase_of_mem hj]
      omega
    · rw [Finset.erase_eq_of_notMem hj]
      omega
  calc
    _ ≤ (B.erase j).card*b := Nat.mul_le_mul_right _ hsize
    _ = ∑ _i ∈ B.erase j, b := by simp
    _ ≤ ∑ i ∈ B.erase j, (E i).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
      obtain ⟨hit, hiE⟩ := Finset.mem_filter.mp hb
      exact hgap i (Finset.mem_erase.mpr ⟨hne, hit⟩) hiE
    _ ≤ ∑ i ∈ T.erase j, (E i).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hb).1⟩
      · intros
        omega
    _ ≤ _ := hbudget

theorem rank_ten_charge {I : Type} (T U : Finset I) (hUT : U ⊆ T)
    (R M : I → ℕ) (hn : 30 ≤ T.card) (hu : 24 ≤ U.card)
    (hr : ∀ i ∈ T, 64 ≤ R i) (hR : ∑ i ∈ T, R i ≤ 2048)
    (hM : ∑ i ∈ U, M i ≤ 68)
    (hh : ∀ i ∈ U, (16 - M i)*32 ≤ 6*R i) : False := by
  classical
  have he (i) (hi : i ∈ T) : R i = 64 + (R i - 64) := by have := hr i hi; omega
  have htot : (∑ i ∈ T, R i) = T.card*64 + ∑ i ∈ T, (R i - 64) := by
    calc
      _ = ∑ i ∈ T, (64 + (R i - 64)) := Finset.sum_congr rfl he
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hsur : (∑ i ∈ U, (R i - 64)) ≤ ∑ i ∈ T, (R i - 64) :=
    Finset.sum_le_sum_of_subset_of_nonneg hUT (by intros; omega)
  have hc (i) (hi : i ∈ U) : 128 ≤ M i * 32 + 6 * (R i - 64) := by
    have := hh i hi
    have := hr i (hUT hi)
    omega
  have hs : U.card * 128 ≤ (∑ i ∈ U, M i) * 32 + 6 * ∑ i ∈ U, (R i - 64) := by
    calc
      _ = ∑ _i ∈ U, 128 := by simp
      _ ≤ ∑ i ∈ U, (M i*32 + 6*(R i-64)) := Finset.sum_le_sum hc
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  omega

theorem enough_short_coordinates {J : Type} (rows : Finset J) (w : J → ℕ)
    (hn : rows.card = 17) (hpos : ∀ j ∈ rows, 0 < w j)
    (hs : (rows.filter fun j => w j = 1).card ≤ 4)
    (ht : (∑ j ∈ rows, w j) ≤ 32) :
    30 ≤ ∑ j ∈ rows, w j ∧ 26 ≤ ∑ j ∈ rows, if w j ≤ 2 then w j else 0 := by
  classical
  have hf : (∑ j ∈ rows, if w j = 1 then 1 else 0) ≤ 4 := by
    rw [← Finset.sum_filter]
    simpa using hs
  have h₁ (j) (hj : j ∈ rows) : 2 ≤ w j + (if w j = 1 then 1 else 0) := by
    have := hpos j hj
    split <;> omega
  have h₂ (j) (hj : j ∈ rows) :
      6 ≤ 2*w j + (if w j ≤ 2 then w j else 0) + 3*(if w j = 1 then 1 else 0) := by
    have := hpos j hj
    split <;> split <;> omega
  have ha := Finset.sum_le_sum h₁
  have hb := Finset.sum_le_sum h₂
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hn] at ha hb
  norm_num at ha hb
  omega

end SyndromePacking
```
