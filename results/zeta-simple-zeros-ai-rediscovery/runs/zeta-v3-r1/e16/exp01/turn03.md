```lean
namespace TwoRootCounting

open Filter
open scoped Topology

noncomputable section

def point (w : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) + I * w

theorem point_injective : Function.Injective point := by
  intro u v h
  have h' : I * u = I * v := add_left_cancel h
  exact mul_left_cancel₀ Complex.I_ne_zero h'

private def S (T : ℝ) : Set ℂ :=
  {z | IsNontrivialZero z ∧ z.re = 1/2 ∧ 0 < z.im ∧ z.im ≤ T ∧
    analyticOrderAt riemannZeta z = 1}

theorem finite_simple_set (T : ℝ) : (S T).Finite := by
  let c : ℝ → ℂ := fun t => ((1/2 : ℝ) : ℂ) + (t : ℂ) * I
  let K := c '' Icc 0 T
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hK : IsCompact K := isCompact_Icc.image hc
  have hr (t : ℝ) : (c t).re = 1/2 := by simp [c, Complex.mul_re]
  have hi (t : ℝ) : (c t).im = t := by simp [c, Complex.mul_im]
  have ha : AnalyticOnNhd ℂ riemannZeta K := by
    rintro z ⟨t, _, rfl⟩
    have hn : c t ∈ ({1} : Set ℂ)ᶜ := by
      intro he
      have hh := congrArg Complex.re (show c t = 1 from he)
      rw [hr, Complex.one_re] at hh
      norm_num at hh
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with w hw
    exact differentiableAt_riemannZeta hw
  let D := MeromorphicOn.divisor riemannZeta K
  apply (D.finiteSupport hK).subset
  rintro z ⟨_, hz, hp, ht, ho⟩
  have hm : z ∈ K :=
    ⟨z.im, ⟨hp.le, ht⟩, Complex.ext ((hr _).trans hz.symm) (hi _)⟩
  change MeromorphicOn.divisor riemannZeta K z ≠ 0
  rw [ha.meromorphicOn.divisor_apply hm, (ha z hm).meromorphicOrderAt_eq, ho]
  exact one_ne_zero

theorem family_count {T : ℝ} {k : ℕ} (B : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hpair : ∀ i, ∃ u v : ℂ, Z i = u ::ₘ {v} ∧ u ≠ v ∧ u.im = 0 ∧ v.im = 0)
    (hlist : ∀ i, ∀ w ∈ Z i, w ∈ B i ∧ point w ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta (point w) = ((Z i).count w : ℕ∞)) :
    2 * k ≤ simpleCriticalZeroCount T := by
  classical
  choose u v he hn hu hv using hpair
  let w (a : Fin k × Bool) := if a.2 then v a.1 else u a.1
  have hw (a : Fin k × Bool) :
      w a ∈ Z a.1 ∧ (w a).im = 0 ∧ (Z a.1).count (w a) = 1 := by
    rcases a with ⟨i, b⟩
    cases b <;> simp [w, he i, hn i, (hn i).symm, hu i, hv i]
  have hinj : Function.Injective w := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hij : i = j := by
      by_contra hh
      apply Set.disjoint_left.mp (hd hh) (hlist i _ (hw (i,b)).1).1
      rw [h]
      exact (hlist j _ (hw (j,d)).1).1
    subst j
    cases b <;> cases d
    · rfl
    · exact (hn i h).elim
    · exact (hn i h.symm).elim
    · rfl
  have hsub : Set.range (point ∘ w) ⊆ S T := by
    rintro z ⟨a, rfl⟩
    obtain ⟨hm, hreal, hcnt⟩ := hw a
    obtain ⟨_, hz, ho⟩ := hlist a.1 _ hm
    refine ⟨hz.1, ?_, hz.2.1, hz.2.2, ?_⟩
    · simp [point, Complex.mul_re, hreal]
    · simpa only [Function.comp_apply, hcnt, Nat.cast_one] using ho
  have hcard := Set.ncard_le_ncard hsub (finite_simple_set T)
  rw [Set.ncard_range_of_injective (point_injective.comp hinj)] at hcard
  change 2 * k ≤ (S T).ncard
  simpa [Nat.mul_comm] using hcard

end
end TwoRootCounting
```
