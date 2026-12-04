```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem tr_comm {d : ℕ} (x y : Cube d) : tr x y = tr y x := by
  funext j
  change Bool.xor (x j) (y j) = Bool.xor (y j) (x j)
  cases x j <;> cases y j <;> rfl

theorem tr_zero {d : ℕ} (x : Cube d) : tr (fun _ => false) x = x := by
  funext j
  change Bool.xor false (x j) = x j
  cases x j <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

/-- For a singleton row its rising edge starts at zero; for a pair row the
edge for each coordinate starts at its mate. At another accepting endpoint,
every failed exit therefore consumes a distinct sensitive mate. -/
theorem misses_at_endpoint {d s : ℕ} {I : Type} (T U : Finset I)
    (v : I → Cube d) (g : Cube d → Bool) (base : I → Cube d) (mate : I → I)
    (hmT : ∀ i ∈ U, mate i ∈ T)
    (hinj : ∀ i ∈ U, ∀ j ∈ U, mate i = mate j → i = j)
    (hbase : ∀ i ∈ U, base i = (fun _ => false) ∨ base i = v (mate i))
    (e : Cube d) (he : g e = true)
    (hs : (T.filter fun k => g (tr e (v k)) ≠ g e).card ≤ s) :
    (U.filter fun i => tr (base i) e ∈ rising g (v i)).card ≤ s := by
  classical
  let M := U.filter fun i => tr (base i) e ∈ rising g (v i)
  let D := T.filter fun k => g (tr e (v k)) ≠ g e
  have hh (i : ↥M) : mate i ∈ D := by
    obtain ⟨hi, hA⟩ := Finset.mem_filter.mp i.property
    have hz := (Finset.mem_filter.mp hA).2.1
    rcases hbase i hi with h | h
    · rw [h, tr_zero, he] at hz
      contradiction
    · rw [h, tr_comm] at hz
      exact Finset.mem_filter.mpr ⟨hmT i hi, by simp [hz, he]⟩
  let F : ↥M → ↥D := fun i => ⟨mate i, hh i⟩
  have hF : Function.Injective F := by
    intro i j h
    exact Subtype.ext (hinj i (Finset.mem_filter.mp i.property).1
      j (Finset.mem_filter.mp j.property).1 (congrArg Subtype.val h))
  have hc : M.card ≤ D.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF
  exact hc.trans hs

theorem double_count_misses {I J : Type} (U : Finset I) (rows : Finset J)
    (miss : I → J → Prop) [DecidableRel miss] (s : ℕ)
    (h : ∀ j ∈ rows, (U.filter fun i => miss i j).card ≤ s) :
    (∑ i ∈ U, (rows.filter (miss i)).card) ≤ rows.card*s := by
  classical
  have hc {V : Type} (A : Finset V) (p : V → Prop) [DecidablePred p] :
      (A.filter p).card = ∑ x ∈ A, if p x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ U, ∑ j ∈ rows, if miss i j then 1 else 0 := by
      exact Finset.sum_congr rfl fun i _ => hc rows (miss i)
    _ = ∑ j ∈ rows, ∑ i ∈ U, if miss i j then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ rows, s := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← hc]
      exact h j hj
    _ = _ := by simp

/-- Numerical contradiction using the total rising-edge budget at rank ten.
`U` consists of singleton and pair coordinates, `M i` counts missed rows. -/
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
  have hsum := Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  omega

end SyndromePacking
```
