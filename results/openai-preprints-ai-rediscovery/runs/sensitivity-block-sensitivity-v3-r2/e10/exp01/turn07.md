```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun i => Bool.xor (x i) (t i)

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

theorem sum_tr_nat {d : ℕ} (t : Cube d) (F : Cube d → ℕ) :
    (∑ x, F (tr x t)) = ∑ x, F x := by
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  exact e.sum_comp F

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

theorem sum_indicators {I : Type} (T : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ T, if p i then (1 : ℕ) else 0) = (T.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem twice_rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) :
    2 * (rising g t).card = ∑ z, if g (tr z t) ≠ g z then 1 else 0 := by
  classical
  let F : Cube d → ℕ := fun z => if g z = false ∧ g (tr z t) = true then 1 else 0
  have hc : (rising g t).card = ∑ z, F z :=
    (sum_indicators Finset.univ (fun z => g z = false ∧ g (tr z t) = true)).symm
  calc
    _ = (∑ z, F z) + ∑ z, F z := by rw [two_mul, hc]
    _ = (∑ z, F z) + ∑ z, F (tr z t) :=
      congrArg (fun n => (∑ z, F z) + n) (sum_tr_nat t F).symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F]
      rw [tr_cancel]
      cases g z <;> cases g (tr z t) <;> decide

theorem rising_nonempty {d : ℕ} (g : Cube d → Bool) (t : Cube d)
    (ht : ∃ z, g (tr z t) ≠ g z) : (rising g t).Nonempty := by
  obtain ⟨z, hz⟩ := ht
  cases h : g z with
  | false =>
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩⟩
    cases h' : g (tr z t) <;> simp_all
  | true =>
    refine ⟨tr z t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rwa [tr_cancel]⟩⟩
    cases h' : g (tr z t) <;> simp_all

theorem total_rising_budget {d s : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s) :
    (∑ i ∈ T, 2 * (rising g (v i)).card) ≤ 2^d*s := by
  classical
  simp_rw [twice_rising]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z : Cube d, s := by
      apply Finset.sum_le_sum
      intro z _
      rw [sum_indicators]
      exact hs z
    _ = _ := by simp [Cube, Fintype.card_pi]

theorem some_rare_rising {d s : ℕ} {I : Type} (T : Finset I) (hn : T.Nonempty)
    (v : I → Cube d) (g : Cube d → Bool)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s) :
    ∃ i ∈ T, T.card * (2 * (rising g (v i)).card) ≤ 2^d*s := by
  classical
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image (fun j => 2 * (rising g (v j)).card) hn
  refine ⟨i, hi, ?_⟩
  calc
    _ = ∑ _j ∈ T, 2 * (rising g (v i)).card := by simp
    _ ≤ ∑ j ∈ T, 2 * (rising g (v j)).card :=
      Finset.sum_le_sum fun j hj => hmin j hj
    _ ≤ _ := total_rising_budget T v g hs

theorem rare_cell_at_rank_nine {d : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool) (hd : d ≤ 9) (hn : 30 ≤ T.card)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ 4) :
    ∃ i ∈ T, (rising g (v i)).Nonempty ∧ (rising g (v i)).card ≤ 34 := by
  have hp : 2^d ≤ 512 := by
    calc
      (2 : ℕ)^d ≤ 2^9 := Nat.pow_le_pow_right (by decide) hd
      _ = 512 := by decide
  obtain ⟨i, hi, h⟩ := some_rare_rising T (Finset.card_pos.mp (by omega)) v g hs
  have h' := Nat.mul_le_mul_right (2 * (rising g (v i)).card) hn
  exact ⟨i, hi, rising_nonempty _ _ (hact i hi), by omega⟩

end SyndromePacking
```
