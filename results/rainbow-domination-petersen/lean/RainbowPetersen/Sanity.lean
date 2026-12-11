import RainbowPetersen.Main

/-!
# The definitions are not vacuous: the analogous bound fails at t = 1

At t = 1 (t ≡ 1 mod 6) the generalized Petersen graph P(6, 1) has a singleton rainbow 3-dominating function of weight 6 = 6t, so the bound 6t + 3 of `singleton_rainbow3_lower_bound` fails there. This checks that `Adj` and `IsRDF` admit valid functions of small weight, so the main theorem does not hold for a trivial reason.
-/

set_option maxHeartbeats 1000000

namespace RainbowPetersen

instance (n t : ℕ) (a b : Vtx n) : Decidable (Adj n t a b) := by unfold Adj; infer_instance

/-- u_0,u_2,u_4 get colours 0,1,2; v_1,v_3,v_5 get colours 2,0,1; the other six vertices are empty. -/
def f61 : Vtx 6 → Option (Fin 3) := fun v =>
  if v.2 = decide (v.1.val % 2 = 1) then
    some ⟨(v.1.val / 2 + (if v.2 then 2 else 0)) % 3, Nat.mod_lt _ (by norm_num)⟩
  else none

theorem f61_rdf : IsRDF 6 1 f61 := by
  unfold IsRDF
  decide

theorem f61_weight : (Finset.univ.filter (fun v : Vtx 6 => f61 v ≠ none)).card = 6 := by
  decide

theorem bound_fails_at_t1 :
    ¬ (∀ f : Vtx (6 * 1) → Option (Fin 3), IsRDF (6 * 1) 1 f →
        6 * 1 + 3 ≤ Set.ncard {v | f v ≠ none}) := by
  intro h
  have h1 : 6 * 1 + 3 ≤ Set.ncard {v : Vtx 6 | f61 v ≠ none} := h f61 f61_rdf
  have h2 : Set.ncard {v : Vtx 6 | f61 v ≠ none} = 6 := by
    rw [Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_setOf]
    exact f61_weight
  rw [h2] at h1
  omega

end RainbowPetersen
