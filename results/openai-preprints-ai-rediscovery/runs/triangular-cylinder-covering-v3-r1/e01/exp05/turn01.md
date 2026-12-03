```lean
namespace Coplanar

def sectionAt (K : Set Space) (n : Space) (t : ℝ) : Set Space :=
  K ∩ {x | inner ℝ n x = t}

def gaps (S : Set Space) (v : Space) : Set ℝ :=
  (fun p : Space × Space => inner ℝ v p.1 - inner ℝ v p.2) '' (S ×ˢ S)

noncomputable def width (S : Set Space) (v : Space) : ℝ :=
  sSup (gaps S v)

theorem compact_sectionAt {K : Set Space} (hK : IsCompact K) (n : Space) (t : ℝ) :
    IsCompact (sectionAt K n t) := by
  apply hK.inter_right
  exact isClosed_eq (by fun_prop : Continuous (fun x : Space => inner ℝ n x)) continuous_const

theorem compact_gaps {S : Set Space} (hS : IsCompact S) (v : Space) :
    IsCompact (gaps S v) := by
  apply (hS.prod hS).image
  fun_prop

theorem nonempty_gaps {S : Set Space} (hS : S.Nonempty) (v : Space) :
    (gaps S v).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨_, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩

theorem gap_le_width {S : Set Space} (hS : IsCompact S) (v : Space)
    {x y : Space} (hx : x ∈ S) (hy : y ∈ S) :
    inner ℝ v x - inner ℝ v y ≤ width S v := by
  apply le_csSup (compact_gaps hS v).bddAbove
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

#check IsCompact.isGreatest_sSup
#check IsCompact.sSup_mem
#check IsCompact.exists_isMaxOn
#check inner_add_right
#check real_inner_smul_right
#check Convex
#check MeasureTheory.integral_Icc_eq_integral_Ioc
#check ConcaveOn.le_map_midpoint

end Coplanar
```
