```lean
theorem thinning_power_parameters (k : ℕ) (hk : 1 ≤ k)
    (D ε h m : ℝ) (hD : 1 ≤ D) (hε : ε ≤ k) (hh : 0 ≤ h)
    (hm : m ≤ h * D ^ ((k : ℝ) - ε)) :
    let p : ℝ := D ^ (ε / k) / (4 * D)
    0 < p ∧ p ≤ 1 ∧ p^(k+1) * m ≤ p * h / 4 ∧
      Real.log (4 * p * D) = (ε / k) * Real.log D := by
  dsimp only
  let x : ℝ := D ^ (ε / k)
  let p : ℝ := x / (4 * D)
  change 0 < p ∧ p ≤ 1 ∧ p^(k+1) * m ≤ p * h / 4 ∧
    Real.log (4*p*D) = (ε / k) * Real.log D
  have hd : 0 < D := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx : 0 < x := Real.rpow_pos_of_pos hd _
  have hp : 0 < p := div_pos hx (by positivity)
  have hxd : x ≤ D := calc
    x ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD
      ((div_le_iff₀ hk').mpr (by simpa using hε))
    _ = D := Real.rpow_one _
  have hxk : x^k = D^ε := by
    change (D ^ (ε / k)) ^ k = D ^ ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, div_mul_cancel₀ _ hk'.ne']
  have hprod : x^k * D^((k : ℝ) - ε) = D^k := by
    rw [hxk, ← Real.rpow_add hd, add_sub_cancel, Real.rpow_natCast]
  have hnorm : p^k * D^((k : ℝ) - ε) = 1 / (4 : ℝ)^k := by
    dsimp [p]
    rw [div_pow, mul_pow]
    field_simp [hd.ne']
    nlinarith only [hprod]
  have hfour : (4 : ℝ) ≤ 4^k := by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hk)
  have hfrac : 1 / (4 : ℝ)^k ≤ 1/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hscale : 4*p*D = x := by dsimp [p]; field_simp
  refine ⟨hp, (div_le_iff₀ (show 0 < 4*D by positivity)).mpr (by linarith), ?_, ?_⟩
  · calc
      p^(k+1) * m ≤ p^(k+1) * (h * D^((k : ℝ) - ε)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = p*h*(p^k * D^((k : ℝ) - ε)) := by rw [pow_succ]; ring
      _ ≤ p*h*(1/4) := mul_le_mul_of_nonneg_left (hnorm.le.trans hfrac)
        (mul_nonneg hp.le hh)
      _ = _ := by ring
  · rw [hscale]
    exact Real.log_rpow hd _

theorem thinning_cliqueFree_induce {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W U : Finset V) (t : ℕ)
    (hUW : U ⊆ W) (hfree : ∀ C ∈ (G.cliqueFinset t).filter (· ⊆ W), ¬ C ⊆ U) :
    (G.induce (U : Set V)).CliqueFree t := by
  classical
  intro C hC
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hCU : C.map e ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  have hcl : G.IsNClique t (C.map e) := by
    apply SimpleGraph.isNClique_iff.mpr
    refine ⟨?_, by simpa using (SimpleGraph.isNClique_iff.mp hC).2⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact (SimpleGraph.isNClique_iff.mp hC).1 ha hb (fun he => hne (congrArg e he))
  exact hfree _ (Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl, fun _ hx => hUW (hCU hx)⟩) hCU

theorem thinning_degree_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : ↥U) :
    (G.induce (U : Set V)).degree v = (U.filter (G.Adj v.val)).card := by
  classical
  let H := G.induce (U : Set V)
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (H.neighborFinset v).map e = U.filter (G.Adj v.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨a.property, (SimpleGraph.mem_neighborFinset _ _ _).mp ha⟩
    · intro hx
      obtain ⟨hxU, hAdj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hAdj, rfl⟩
  have hc := congrArg Finset.card he
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] using hc

#find _ ≤ SimpleGraph.indepNum _
#find SimpleGraph.indepNum _ ≤ SimpleGraph.indepNum _
```
