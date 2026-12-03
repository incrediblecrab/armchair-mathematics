```lean
open Set Filter Topology
namespace ZoomTests

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_finite_tests {A J : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (radius : J → ℝ) (q : A → J → ℝ)
    (hc : ∀ j, Continuous (fun a => q a j))
    (hdetect : ∀ a ∈ K, ∃ j, q a j ≠ 0) :
    ∃ (H : Finset J) (n : ℕ) (O : Set A), IsOpen O ∧ K ⊆ O ∧
      ∀ a ∈ O, ∃ j ∈ H, radius j < (n : ℝ) + 1 ∧
        1 / ((n : ℝ) + 1) < |q a j| := by
  classical
  let G (i : J × ℕ) : Set A :=
    {a | radius i.1 < (i.2 : ℝ) + 1 ∧ 1 / ((i.2 : ℝ) + 1) < |q a i.1|}
  have ho (i) : IsOpen (G i) := IsOpen.inter isOpen_const
    (isOpen_lt continuous_const (hc i.1).abs)
  have hcov : K ⊆ ⋃ i, G i := by
    intro a ha
    obtain ⟨j,hj⟩ := hdetect a ha
    have hpos := abs_pos.mpr hj
    obtain ⟨n,hn⟩ := exists_nat_gt (max (radius j) (1 / |q a j|))
    have hr := (le_max_left (radius j) (1 / |q a j|)).trans_lt hn
    have hv := (div_lt_iff₀ hpos).1 ((le_max_right (radius j) (1 / |q a j|)).trans_lt hn)
    refine mem_iUnion.mpr ⟨(j,n), ?_⟩
    change radius j < (n : ℝ) + 1 ∧ 1 / ((n : ℝ) + 1) < |q a j|
    exact ⟨by linarith, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover G ho hcov
  refine ⟨S.image Prod.fst, S.sup Prod.snd, ⋃ i ∈ S, G i,
    isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ho i)), hS, ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨hiS,hi⟩ := mem_iUnion.mp hi
  have hn : i.2 ≤ S.sup Prod.snd := Finset.le_sup (f := Prod.snd) hiS
  have hle : (i.2 : ℝ) + 1 ≤ ((S.sup Prod.snd : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hn
  exact ⟨i.1, Finset.mem_image_of_mem _ hiS, hi.1.trans_le hle,
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hle).trans_lt hi.2⟩

theorem zoom_vorticity_balance_at (ω : X × ℝ → ℝ) (D : (X × ℝ) →L[ℝ] ℝ)
    (x₀ y : X) (T τ n F : ℝ) (r s : ℝ → ℝ)
    (hr : HasDerivAt r (-(r τ / 2)) τ) (hs : HasDerivAt s (-(s τ)) τ)
    (hω : HasFDerivAt ω D (x₀ + r τ • y, T - s τ))
    (hphys : D (0,1) + n = F) :
    deriv (fun u => s u * ω (x₀ + r u • y, T - s u)) τ +
      s τ * ω (x₀ + r τ • y,T - s τ) + s τ * r τ / 2 * D (y,0) +
      s τ ^ 2 * n = s τ ^ 2 * F := by
  have hx := (hasDerivAt_const τ x₀).add (hr.smul_const y)
  have ht := (hasDerivAt_const τ T).sub hs
  have hp := hx.prodMk ht
  have hw := hω.comp_hasDerivAt τ hp
  have h := (hs.mul hw).deriv
  change deriv (fun u => s u * ω (x₀ + r u • y, T - s u)) τ = _ at h
  rw [h]
  have hv : (0 + (-(r τ / 2)) • y, (0 : ℝ) - -s τ) =
      (-(r τ / 2)) • (y,(0 : ℝ)) + s τ • ((0 : X),(1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  rw [← hphys]
  ring

open scoped Laplacian
set_option pp.notation false in
#check fun (v : X → X) => Δ v
#check HasDerivAt.prodMk
#check HasFDerivAt.comp_hasDerivAt
#check HasDerivAt.smul_const
#check gradient
#check IsSymmSndFDerivAt
#check ContDiff.fderiv_right
end ZoomTests
```
