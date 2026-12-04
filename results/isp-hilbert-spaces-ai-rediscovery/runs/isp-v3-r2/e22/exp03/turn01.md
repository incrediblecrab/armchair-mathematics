```lean
theorem pencil_factor_invariant
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S U V : X →L[ℂ] X) (T : H →L[ℂ] H)
    (E : X →L[ℂ] H) (i : H →L[ℂ] X)
    (hi : ∀ h, E (i h) = h)
    (hE : ∀ x, E (S x) = T (E x))
    (hker : ∀ x, E x = 0 ↔ ∃ y, U (V y) = x)
    (hSU : ∀ x, S (U x) = U (S x))
    (hc : IsClosed (Set.range fun x => U x))
    (hUi : Function.Injective U)
    (hU : ¬ Function.Surjective U) (hV : ¬ Function.Surjective V) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let L := U.toLinearMap.range
  let M := L.comap i.toLinearMap
  have hdiff (x : X) : x - i (E x) ∈ L := by
    obtain ⟨y, hy⟩ := (hker (x - i (E x))).mp (by rw [map_sub, hi, sub_self])
    exact ⟨V y, hy⟩
  have lift_mem (x : X) : E x ∈ M ↔ x ∈ L := by
    change i (E x) ∈ L ↔ x ∈ L
    constructor
    · intro hm
      simpa using L.add_mem (hdiff x) hm
    · intro hx
      simpa using L.sub_mem hx (hdiff x)
  refine ⟨M, hc.preimage i.continuous, ?_, ?_, ?_⟩
  · intro hb
    apply hV
    intro x
    have hz : E (U x) ∈ M := (lift_mem _).mpr ⟨x, rfl⟩
    rw [hb] at hz
    obtain ⟨y, hy⟩ := (hker _).mp (by simpa using hz)
    exact ⟨y, hUi hy⟩
  · intro ht
    apply hU
    intro x
    exact (lift_mem x).mp (by simp [ht])
  · intro x hx
    obtain ⟨y, hy⟩ : ∃ y, U y = i x := hx
    rw [← hi x, ← hE]
    apply (lift_mem _).mpr
    exact ⟨S y, (hSU y).symm.trans (congrArg S hy)⟩

#check Memℓp
#check memℓp_gen_iff
#check lp.hasSum_norm
#check lp.norm_apply_le_norm
#check lp.evalCLM
#check Summable.of_norm_bounded
#check Summable.tsum_le_tsum_of_inj
#check hasSum_geometric_of_lt_one
```
