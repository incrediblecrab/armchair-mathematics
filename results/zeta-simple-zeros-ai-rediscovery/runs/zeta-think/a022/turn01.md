```lean
namespace LittlewoodFactorization

open Filter Set Topology

/-- On a compact preconnected set, all zeros can be removed simultaneously with
their exact analytic multiplicities. The remainder is analytic even at the
removed zeros, and the factorization is an identity of functions. -/
theorem remove_all_zeros {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f K) {c : ℂ} (hc : c ∈ K) (hc₀ : f c ≠ 0) :
    ∃ (S : Finset ℂ) (u : ℂ → ℂ),
      (∀ r : ℂ, r ∈ S ↔ r ∈ K ∧ f r = 0) ∧
      AnalyticOnNhd ℂ u K ∧ (∀ r ∈ K, u r ≠ 0) ∧
      ∀ w : ℂ, f w = (∏ r ∈ S, (w - r) ^ (analyticOrderAt f r).toNat) * u w := by
  classical
  let m (z : ℂ) := (analyticOrderAt f z).toNat
  have hm (z : ℂ) (hz : z ∈ K) : analyticOrderAt f z = (m z : ℕ∞) := by
    have hn : analyticOrderAt f z ≠ ⊤ := by
      intro ht
      exact hc₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hconn hz (analyticOrderAt_eq_top.mp ht) hc)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f z :=
      WithTop.ne_top_iff_exists.mp hn
    simp only [m, ← hk, ENat.toNat_natCast]
  have hm₀ (z : ℂ) (hz : z ∈ K) (hfz : f z = 0) : m z ≠ 0 := by
    intro he
    have h : analyticOrderAt f z = 0 := by
      simpa only [he, Nat.cast_zero] using hm z hz
    exact (analyticOrderAt_eq_zero.mp h).elim (fun hn => hn (hf z hz)) (fun hn => hn hfz)
  let D := MeromorphicOn.divisor f K
  have hfin := D.finiteSupport hK
  let S := hfin.toFinset.filter (fun z : ℂ => z ∈ K ∧ f z = 0)
  have hS (z : ℂ) : z ∈ S ↔ z ∈ K ∧ f z = 0 := by
    simp only [S, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro hz
      refine ⟨hfin.mem_toFinset.mpr ?_, hz⟩
      change MeromorphicOn.divisor f K z ≠ 0
      rw [hf.meromorphicOn.divisor_apply hz.1, (hf z hz.1).meromorphicOrderAt_eq, hm z hz.1]
      change (m z : ℤ) ≠ 0
      exact_mod_cast hm₀ z hz.1 hz.2
  let P (U : Finset ℂ) (w : ℂ) := ∏ r ∈ U, (w - r) ^ m r
  have hPa (U : Finset ℂ) (x : ℂ) : AnalyticAt ℂ (P U) x := by
    induction U using Finset.induction_on with
    | empty =>
      simpa [P] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x)
    | insert r U hr ih =>
      have hl : AnalyticAt ℂ (fun w : ℂ => w - r) x := analyticAt_id.sub analyticAt_const
      simpa only [P, Finset.prod_insert hr] using (hl.pow (m r)).mul ih
  have hPn (U : Finset ℂ) {x : ℂ} (hx : x ∉ U) : P U x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    rintro rfl
    exact hx hr
  have hPe (r : ℂ) (hr : r ∈ S) (w : ℂ) :
      P S w = (w - r) ^ m r * P (S.erase r) w :=
    (Finset.mul_prod_erase S (fun v => (w - v) ^ m v) hr).symm
  have hlocal (r : ℂ) : ∃ b : ℂ → ℂ, r ∈ S →
      AnalyticAt ℂ b r ∧ b r ≠ 0 ∧ f =ᶠ[𝓝 r] fun w => (w - r) ^ m r * b w := by
    by_cases hr : r ∈ S
    · have hrK := ((hS r).mp hr).1
      obtain ⟨b, hb, hu, he⟩ := (hf r hrK).analyticOrderAt_eq_natCast.mp (hm r hrK)
      exact ⟨b, fun _ => ⟨hb, hu, by simpa only [smul_eq_mul] using he⟩⟩
    · exact ⟨f, fun h => (hr h).elim⟩
  choose b hb using hlocal
  let u (w : ℂ) := if w ∈ S then b w w / P (S.erase w) w else f w / P S w
  have avoid (U : Finset ℂ) (x : ℂ) (hx : x ∉ U) : ∀ᶠ w in 𝓝 x, w ∉ U :=
    U.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
  have hu (x : ℂ) (hx : x ∈ S) :
      u =ᶠ[𝓝 x] fun w => b x w / P (S.erase x) w := by
    filter_upwards [avoid (S.erase x) x (by simp), (hb x hx).2.2] with w hw he
    by_cases hwx : w = x
    · subst w
      simp [u, hx]
    · have hws : w ∉ S := fun h => hw (Finset.mem_erase.mpr ⟨hwx, h⟩)
      change u w = b x w / P (S.erase x) w
      simp only [u, if_neg hws]
      rw [he, hPe x hx w]
      have hp := pow_ne_zero (m x) (sub_ne_zero.mpr hwx)
      field_simp [hp, hPn (S.erase x) hw] <;> ring
  refine ⟨S, u, hS, ?_, ?_, ?_⟩
  · intro x hxK
    by_cases hx : x ∈ S
    · have H : AnalyticAt ℂ (fun w => b x w / P (S.erase x) w) x :=
        (hb x hx).1.div (hPa _ x) (hPn _ (by simp))
      exact H.congr (hu x hx).symm
    · have H : AnalyticAt ℂ (fun w => f w / P S w) x :=
        (hf x hxK).div (hPa S x) (hPn S hx)
      apply H.congr
      filter_upwards [avoid S x hx] with w hw
      simp [u, hw]
  · intro x hxK
    by_cases hx : x ∈ S
    · have he : P (S.erase x) x ≠ 0 := hPn _ (by simp)
      simpa only [u, if_pos hx] using div_ne_zero (hb x hx).2.1 he
    · have he : f x ≠ 0 := fun hz => hx ((hS x).mpr ⟨hxK, hz⟩)
      simpa only [u, if_neg hx] using div_ne_zero he (hPn S hx)
  · intro w
    change f w = P S w * u w
    by_cases hw : w ∈ S
    · obtain ⟨hwK, hz⟩ := (hS w).mp hw
      rw [hPe w hw w, hz]
      simp [hm₀ w hwK hz]
    · simp only [u, if_neg hw]
      field_simp [hPn S hw] <;> ring

end LittlewoodFactorization
```
