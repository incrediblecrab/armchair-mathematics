```lean
open Filter Complex Set
open scoped Topology BigOperators

theorem analytic_logDeriv_remainder_of_finite_divisor
    {f : ℂ → ℂ} {K : Set ℂ} (P : Finset ℂ) (m : ℂ → ℕ)
    (hf : ∀ p ∈ K, AnalyticAt ℂ f p)
    (hPK : ∀ p ∈ P, p ∈ K)
    (hcover : ∀ p ∈ K, f p = 0 → p ∈ P)
    (hm : ∀ p ∈ P, analyticOrderAt f p = m p) :
    ∃ R : ℂ → ℂ, (∀ p ∈ K, AnalyticAt ℂ R p) ∧
      ∀ z ∉ P, deriv f z / f z = (∑ p ∈ P, (m p : ℂ) / (z - p)) + R z := by
  classical
  let B (S : Finset ℂ) (z : ℂ) : ℂ := ∑ q ∈ S, (m q : ℂ) / (z - q)
  have hB (S : Finset ℂ) (p : ℂ) (hp : p ∉ S) : AnalyticAt ℂ (B S) p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [B, Finset.sum_empty]
      first | exact analyticAt_const | fun_prop
    | @insert q S hq ih =>
      have hpq : p ≠ q := fun e => hp (Finset.mem_insert.mpr (Or.inl e))
      have hpS : p ∉ S := fun h => hp (Finset.mem_insert.mpr (Or.inr h))
      have hn : p - q ≠ 0 := sub_ne_zero.mpr hpq
      have hterm : AnalyticAt ℂ (fun z : ℂ => (m q : ℂ) / (z - q)) p := by
        first
        | exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn
        | fun_prop (disch := assumption)
      simpa only [B, Finset.sum_insert hq] using hterm.add (ih hpS)
  have avoid (S : Finset ℂ) (p : ℂ) (hp : p ∉ S) :
      ∀ᶠ z in 𝓝 p, z ∉ S :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
  have part (p : ℂ) (hp : p ∈ P) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p →
        deriv f z / f z = (m p : ℂ) / (z - p) + H z := by
    obtain ⟨g, hg, hg₀, hfg⟩ : ∃ g : ℂ → ℂ,
        AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
          f =ᶠ[𝓝 p] (fun z => (z - p) ^ (m p) * g z) :=
      (hf p (hPK p hp)).analyticOrderAt_eq_natCast.mp (hm p hp)
    refine ⟨fun z => deriv g z / g z, hg.deriv.div hg hg₀, ?_⟩
    have hloc : ∀ᶠ z in 𝓝 p,
        f =ᶠ[𝓝 z] (fun w => (w - p) ^ (m p) * g w) := hfg.eventually_nhds
    filter_upwards [hloc, hg.eventually_analyticAt, hg.continuousAt.eventually_ne hg₀]
      with z heq hgz hnz
    intro hne
    have hz : z - p ≠ 0 := sub_ne_zero.mpr hne
    have hid : HasDerivAt (fun w : ℂ => w - p) 1 z := by
      simpa using (hasDerivAt_id z).sub_const p
    have hd : deriv (fun w => (w - p) ^ (m p) * g w) z =
        (m p : ℂ) * (z - p) ^ (m p - 1) * g z + (z - p) ^ (m p) * deriv g z := by
      have e : ((fun w : ℂ => w - p) ^ (m p)) * g =
          (fun w => (w - p) ^ (m p) * g w) := by
        funext w
        simp only [Pi.mul_apply, Pi.pow_apply]
      rw [← e]
      simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using
        ((hid.pow (m p)).mul hgz.differentiableAt.hasDerivAt).deriv
    have hv : f z = (z - p) ^ (m p) * g z := heq.self_of_nhds
    change deriv f z / f z = (m p : ℂ) / (z - p) + deriv g z / g z
    rw [heq.deriv_eq, hd, hv]
    cases m p with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
      field_simp [hz, hnz, pow_ne_zero k hz] <;> ring
  choose H hH hpart using (fun i : {p : ℂ // p ∈ P} => part i.1 i.2)
  let R (z : ℂ) : ℂ := if hz : z ∈ P then H ⟨z, hz⟩ z - B (P.erase z) z
    else deriv f z / f z - B P z
  refine ⟨R, ?_, ?_⟩
  · intro p hpK
    suffices hs : ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ R =ᶠ[𝓝 p] g by
      obtain ⟨g, ha, he⟩ := hs
      first | exact ha.congr he.symm | exact ha.congr he | exact he.analyticAt_iff.mpr ha
    by_cases hp : p ∈ P
    · let i : {q : ℂ // q ∈ P} := ⟨p, hp⟩
      refine ⟨fun z => H i z - B (P.erase p) z,
        (hH i).sub (hB (P.erase p) p (by simp)), ?_⟩
      filter_upwards [avoid (P.erase p) p (by simp), hpart i] with z haway he
      by_cases e : z = p
      · subst z
        simp [R, hp, i]
      · have hz : z ∉ P := fun h => haway (Finset.mem_erase.mpr ⟨e, h⟩)
        have es : B P z = B (P.erase p) z + (m p : ℂ) / (z - p) := by
          dsimp only [B]
          exact (Finset.sum_erase_add _ _ hp).symm
        have ev : deriv f z / f z = (m p : ℂ) / (z - p) + H i z := he e
        simp only [R, dif_neg hz]
        rw [ev, es]
        ring
    · have hn : f p ≠ 0 := fun he => hp (hcover p hpK he)
      refine ⟨fun z => deriv f z / f z - B P z,
        ((hf p hpK).deriv.div (hf p hpK) hn).sub (hB P p hp), ?_⟩
      filter_upwards [avoid P p hp] with z hz
      simp only [R, dif_neg hz]
  · intro z hz
    change deriv f z / f z = B P z + R z
    simp only [R, dif_neg hz]
    ring
```
