```lean
namespace OrderSelector

open Filter Topology
open scoped ComplexConjugate

noncomputable section

def sharp (g : ℂ → ℂ) (z : ℂ) : ℂ := conj (g (conj z))

def energy {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, f i z * sharp (f i) z

def A (F : ℂ → ℂ) (k : ℕ) : ℂ → ℂ :=
  energy (fun j : Fin (k+1) => iteratedDeriv (j : ℕ) F)

private theorem conj_tends (r : ℝ) :
    Tendsto (starRingEnd ℂ) (𝓝 (r : ℂ)) (𝓝 (r : ℂ)) := by
  simpa only [Complex.conj_ofReal] using Complex.continuous_conj.tendsto (r : ℂ)

theorem analytic_sharp {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticAt ℂ g (r : ℂ)) :
    AnalyticAt ℂ (sharp g) (r : ℂ) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(conj_tends r).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with z hz
  simpa [sharp, Function.comp_def] using hz.conj_conj

private theorem analytic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) r) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem energy_order {ι : Type*} [Fintype ι] {r : ℝ} {d : ℕ} (f b : ι → ℂ → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) (r : ℂ))
    (hfactor : ∀ i, f i =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^d * b i z)
    (hnz : ∃ i, b i r ≠ 0) :
    analyticOrderAt (energy f) (r : ℂ) = ((2*d : ℕ) : ℕ∞) := by
  classical
  have ha : AnalyticAt ℂ (energy b) (r : ℂ) :=
    analytic_sum Finset.univ _ fun i => (hb i).mul (analytic_sharp (hb i))
  obtain ⟨i₀, hi₀⟩ := hnz
  have hp : 0 < ∑ i, ‖b i (r : ℂ)‖^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hval : energy b (r : ℂ) = ((∑ i, ‖b i (r : ℂ)‖^2 : ℝ) : ℂ) := by
    simp [energy, sharp, Complex.mul_conj, Complex.sq_norm]
  have hu : energy b (r : ℂ) ≠ 0 := by rw [hval]; exact_mod_cast hp.ne'
  have hall : ∀ᶠ z in 𝓝 (r : ℂ), ∀ i, f i z = (z-r)^d * b i z :=
    Filter.eventually_all.mpr hfactor
  have heq : energy f =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(2*d) * energy b z := by
    filter_upwards [hall, (conj_tends r).eventually hall] with z hz hw
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold sharp
    rw [hz i, hw i]
    simp [two_mul, pow_add] <;> ring
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hf := (((ht.pow (2*d)).mul ha).congr heq.symm)
  exact hf.analyticOrderAt_eq_natCast.mpr ⟨energy b, ha, hu, by
    simpa only [smul_eq_mul] using heq⟩

theorem peel_one {r : ℂ} {g : ℂ → ℂ} (n : ℕ) (hg : AnalyticAt ℂ g r)
    (hu : g r ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      deriv (fun z : ℂ => (z-r)^(n+1)*g z) =ᶠ[𝓝 r] fun z => (z-r)^n*b z := by
  let b := fun z : ℂ => ((n : ℂ)+1)*g z + (z-r)*deriv g z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  have hc0 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨b, (hc.mul hg).add (ht.mul hg.deriv), ?_, ?_⟩
  · simpa [b] using mul_ne_zero hc0 hu
  · filter_upwards [hg.eventually_analyticAt] with z hz
    have hd : HasDerivAt (fun w : ℂ => w-r) 1 z := by
      simpa using (hasDerivAt_id z).sub_const r
    calc
      _ = _ := ((hd.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [b, pow_succ] <;> ring

private theorem jet_factor {F g : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0)
    (hF : F =ᶠ[𝓝 r] fun z => (z-r)^m*g z) (j : ℕ) (hj : j ≤ m) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      iteratedDeriv j F =ᶠ[𝓝 r] fun z => (z-r)^(m-j)*b z := by
  induction j with
  | zero => exact ⟨g, hg, hu, by simpa using hF⟩
  | succ j ih =>
    obtain ⟨b, hb, hb₀, he⟩ := ih (by omega)
    rw [show m-j = (m-(j+1))+1 by omega] at he
    obtain ⟨c, hc, hc₀, he'⟩ := peel_one (m-(j+1)) hb hb₀
    exact ⟨c, hc, hc₀, by rw [iteratedDeriv_succ]; exact he.deriv.trans he'⟩

private theorem jet_analytic {F : ℂ → ℂ} {r : ℂ} (hF : AnalyticAt ℂ F r) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j F) r := by
  induction j with
  | zero => simpa using hF
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem order_A {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) (k : ℕ) :
    analyticOrderAt (A F k) (r : ℂ) = ((2*(m-k) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨g, hg, hu, hfg⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hfg
  have hw (i : Fin (k+1)) : ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv (i : ℕ) F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      ((i : ℕ) = min k m → b r ≠ 0) := by
    let j : ℕ := i
    have hjk : j ≤ k := Nat.le_of_lt_succ i.isLt
    change ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv j F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      (j = min k m → b r ≠ 0)
    by_cases hjm : j ≤ m
    · obtain ⟨c, hc, hc₀, he⟩ := jet_factor hg hu hfg j hjm
      have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
        analyticAt_id.sub analyticAt_const
      refine ⟨fun z => (z-r)^(m-j-(m-k))*c z, (ht.pow _).mul hc, ?_, ?_⟩
      · filter_upwards [he] with z hz
        rw [hz, ← mul_assoc, ← pow_add, show m-k+(m-j-(m-k)) = m-j by omega]
      · intro hj
        have hzero : m-j-(m-k) = 0 := by omega
        simpa [hzero] using hc₀
    · refine ⟨iteratedDeriv j F, jet_analytic hF j, ?_, ?_⟩
      · simp [show m-k = 0 by omega]
      · intro hj; exfalso; omega
  choose b hb he hu' using hw
  let i₀ : Fin (k+1) := ⟨min k m, by omega⟩
  exact energy_order _ b hb he ⟨i₀, hu' i₀ rfl⟩

theorem selector {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) :
    ((analyticOrderAt (A F 0) (r : ℂ)).toNat : ℤ) -
      2*((analyticOrderAt (A F 1) (r : ℂ)).toNat : ℤ) +
      ((analyticOrderAt (A F 2) (r : ℂ)).toNat : ℤ) =
      if m = 1 then 2 else 0 := by
  rw [order_A hF hm 0, order_A hF hm 1, order_A hF hm 2]
  simp only [ENat.toNat_coe]
  split_ifs <;> omega

end
end OrderSelector
```
