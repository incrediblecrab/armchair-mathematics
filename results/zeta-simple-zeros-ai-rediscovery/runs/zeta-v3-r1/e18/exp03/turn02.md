```lean
namespace ZetaUnsmoothing

open Filter
open scoped Topology

noncomputable section

def K (u y : ℝ) : ℝ := Real.exp (-Real.log 2 * y / u)

def simpleSet : Set ℂ :=
  {z | IsNontrivialZero z ∧ z.re = 1/2 ∧ 0 < z.im ∧ analyticOrderAt riemannZeta z = 1}

def totalTerm (u : ℝ) (z : ℂ) : ℝ := (TwoSampleCount.weight z : ℝ) * K u z.im

def simpleTerm (u : ℝ) : ℂ → ℝ := simpleSet.indicator (fun z => K u z.im)

theorem K_anti {u x y : ℝ} (hu : 0 < u) (hxy : x ≤ y) : K u y ≤ K u x := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))) hu.le

theorem K_le_one {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) : K u y ≤ 1 := by
  simpa only [K, mul_zero, zero_div, Real.exp_zero] using K_anti hu hy

theorem K_scale (u y : ℝ) (k : ℕ) : K (u / (k : ℝ)) y = (K u y)^k := by
  unfold K
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

theorem totalTerm_nonneg (u : ℝ) (z : ℂ) : 0 ≤ totalTerm u z :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem weight_of_mem {T : ℝ} {z : ℂ} (hz : z ∈ nontrivialZerosUpTo T) :
    TwoSampleCount.weight z = zetaZeroOrder z :=
  Set.indicator_of_mem (show z ∈ {ρ : ℂ | IsNontrivialZero ρ ∧ 0 < ρ.im} from
    ⟨hz.1, hz.2.1⟩) _

theorem weight_of_simple {z : ℂ} (hz : z ∈ simpleSet) : TwoSampleCount.weight z = 1 := by
  rw [weight_of_mem (T := z.im) (show z ∈ nontrivialZerosUpTo z.im from
    ⟨hz.1, hz.2.2.1, le_rfl⟩)]
  simp [zetaZeroOrder, hz.2.2.2]

theorem finite_height {T u L B : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (k : ℕ)
    (hL : HasSum (totalTerm u) L) (hB : HasSum (simpleTerm (u / ((k+1 : ℕ) : ℝ))) B) :
    (zeroCount T : ℝ) * K u T ≤ L ∧
    B ≤ (simpleCriticalZeroCount T : ℝ) * (1-(K u T)^k) + (K u T)^k * L := by
  classical
  let a := K u T
  have ha : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := K_le_one hu hT
  have hc : 0 ≤ 1 - a^k := sub_nonneg.mpr (pow_le_one₀ ha.le ha₁)
  let f : ℂ → ℕ := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hp (z : ℂ) : (f z : ℝ) * a ≤ totalTerm u z := by
    by_cases hz : z ∈ nontrivialZerosUpTo T
    · change (((nontrivialZerosUpTo T).indicator zetaZeroOrder z : ℕ) : ℝ) * a ≤
        (TwoSampleCount.weight z : ℝ) * K u z.im
      rw [Set.indicator_of_mem hz, weight_of_mem hz]
      exact mul_le_mul_of_nonneg_left (K_anti hu hz.2.2) (Nat.cast_nonneg _)
    · simpa [f, Set.indicator_of_notMem hz] using totalTerm_nonneg u z
  have hev : ∀ᶠ z in cofinite, totalTerm u z < a :=
    hL.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ha)
  have hfinite : (Function.support f).Finite := by
    have hbad : {z : ℂ | totalTerm u z < a}ᶜ.Finite := hev
    apply hbad.subset
    intro z hz
    have hz' : f z ≠ 0 := hz
    have h₁ : (1 : ℝ) ≤ (f z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz'
    exact not_lt_of_ge ((le_mul_of_one_le_left ha.le h₁).trans (hp z))
  let F := hfinite.toFinset
  have hcount : (zeroCount T : ℝ) = ∑ z ∈ F, (f z : ℝ) := by
    rw [zeroCount, finsum_mem_def]
    change ((finsum f : ℕ) : ℝ) = _
    rw [finsum_eq_sum_of_support_subset f (s := F) (by
      intro z hz; exact hfinite.mem_toFinset.mpr hz), Nat.cast_sum]
  constructor
  · calc
      _ = ∑ z ∈ F, (f z : ℝ) * a := by rw [hcount, Finset.sum_mul]
      _ ≤ ∑ z ∈ F, totalTerm u z := Finset.sum_le_sum (fun z _ => hp z)
      _ ≤ L := by
        rw [← hL.tsum_eq]
        exact hL.summable.sum_le_tsum _ (fun z _ => totalTerm_nonneg u z)
  · let S : Set ℂ := {z | IsNontrivialZero z ∧ z.re = 1/2 ∧ 0 < z.im ∧ z.im ≤ T ∧
        analyticOrderAt riemannZeta z = 1}
    have hS : S.Finite := hfinite.subset (by
      rintro z ⟨hz, _, hi, ht, ho⟩
      change (nontrivialZerosUpTo T).indicator zetaZeroOrder z ≠ 0
      rw [Set.indicator_of_mem (show z ∈ nontrivialZerosUpTo T from ⟨hz, hi, ht⟩)]
      simp [zetaZeroOrder, ho])
    let G := hS.toFinset
    have hcard : simpleCriticalZeroCount T = G.card := Set.ncard_eq_toFinset_card S hS
    let sharp := fun z : ℂ => if z ∈ G then 1-a^k else 0
    have hsharp : HasSum sharp ((simpleCriticalZeroCount T : ℝ) * (1-a^k)) := by
      have hh : HasSum sharp (∑ z ∈ G, sharp z) := by
        apply hasSum_sum_of_ne_finset_zero
        intro z hz
        simp [sharp, hz]
      have he : (∑ z ∈ G, sharp z) = ∑ _z ∈ G, (1-a^k) :=
        Finset.sum_congr rfl (fun z hz => if_pos hz)
      simpa only [he, hcard, Finset.sum_const, nsmul_eq_mul] using hh
    apply hasSum_le (g := fun z => sharp z + a^k * totalTerm u z) _ hB
      (hsharp.add (hL.mul_left (a^k)))
    intro z
    by_cases hz : z ∈ simpleSet
    · have hw : 0 < K u z.im := Real.exp_pos _
      have hw₁ : K u z.im ≤ 1 := K_le_one hu hz.2.2.1
      have htot : totalTerm u z = K u z.im := by simp [totalTerm, weight_of_simple hz]
      rw [simpleTerm, Set.indicator_of_mem hz, K_scale, pow_succ, htot]
      by_cases ht : z.im ≤ T
      · have hm : z ∈ G := hS.mem_toFinset.mpr ⟨hz.1, hz.2.1, hz.2.2.1, ht, hz.2.2.2⟩
        rw [show sharp z = 1-a^k from if_pos hm]
        have hh : (K u z.im)^k * K u z.im ≤ 1 * K u z.im :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hw.le hw₁) hw.le
        nlinarith only [hh, mul_nonneg hc (sub_nonneg.mpr hw₁)]
      · have hm : z ∉ G := fun h => ht (hS.mem_toFinset.mp h).2.2.2.1
        rw [show sharp z = 0 from if_neg hm, zero_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hw.le (K_anti hu (le_of_not_ge ht)) k) hw.le
    · rw [simpleTerm, Set.indicator_of_notMem hz]
      exact add_nonneg (show 0 ≤ sharp z by dsimp [sharp]; split_ifs <;> first | exact hc | rfl)
        (mul_nonneg (pow_nonneg ha.le _) (totalTerm_nonneg u z))

end
end ZetaUnsmoothing
```
