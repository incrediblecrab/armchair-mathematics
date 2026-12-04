REPORT:

Neither `answer_P` nor `answer_notP` is proved. **Both proposed seeds continue to \(a=1\), and both end on the critical line.** The seed theorem compiled in Lean. The continuation and endpoint enclosures were certified by the separate interval computation, not in Lean.

**Endpoint results.** Write \(H(s,a)=\zeta(s,a)\). For each seed \(s_k=2\pi i k/\log 2\) below, its branch remains simple throughout \(1/2\le a\le1\). At \(a=1\), the endpoint is the unique zero in the closed disk of radius \(1/8192\) about the indicated center.

| Seed | Exact terminal disk center | Approximate center height |
|---|---|---:|
| \(k=1\) | \(\tfrac12+i\,971330915547/2^{36}\) | \(14.1347251417\) |
| \(k=2\) | \(\tfrac12+i\,1718733045626/2^{36}\) | \(25.0108575801\) |

The real part is **exactly** \(1/2\), not merely close to it. At \(a=1\), \(H(s,1)=\zeta(s)\). A zero \(z\) in either disk is nontrivial, so reflection and conjugation give another zero \(1-\bar z\). This reflection preserves the disk because its center has real part \(1/2\). Uniqueness forces \(z=1-\bar z\).

**Why the computation tracks the same zero.** Turn 2 used 512 parameter intervals of width \(1/1024\) per branch. Floating-point prediction supplied only the dyadic centers \(c_j\); acceptance depended on the following independent interval tests.

1. Euler–Maclaurin summation used 12 initial terms and corrections through \(B_{20}\). On \(-1\le\Re z\le3,\ |\Im z|\le27\), every factor of \((z)_{20}\) has modulus below \(35\). The periodic Bernoulli bound \(2\zeta(20)/(2\pi)^{20}<4/6^{20}\) and \(\int_{12+a}^{\infty}t^{-\Re z-20}\,dt\le 12^{-18}/18\) give remainder bound \(E=4\cdot35^{20}/(18\cdot6^{20}\cdot12^{18})\). All required Cauchy circles of radius \(1/2\) fit in this region, giving derivative remainder bounds \(2E\) and \(8E\).
2. On each cell starting at \(a_j\), put \(D=H_s(c_j,a_j)\) and \(r=24/1024\). The run bounded \(m\le |D|\), \(|H(c_j,a)|\le b\), and \(|H_s(z,a)-D|\le\Delta\) throughout the parameter interval and \(|z-c_j|\le r\). For parameter variation it used \(H_a=-sH(s+1,a)\) and \(H_{sa}=-H(s+1,a)-sH_s(s+1,a)\); for variation in \(z\) it bounded \(H_{ss}\). Across both branches, \(\Delta/m<0.115\) and \(b/[r(m-\Delta)]<0.698\). Thus \(z\mapsto z-H(z,a)/D\) contracts the closed disk into itself. Its unique fixed point is a zero, and \(|H_s|\ge m-\Delta>0\) makes that zero simple.
3. At each knot the stronger test \(|H(c_j,a_j)|/[(m-\Delta)/8192]<0.193\) places the zero in the smaller disk of radius \(1/8192\). The first small disk contains the exact seed. At every subsequent knot the run checked \(|c_j-c_{j-1}|+1/8192<r\), so the new small disk lies in the preceding uniqueness disk. The roots therefore agree at the knot. Simplicity and the implicit-function theorem give local analytic dependence, so these checks identify one branch from seed to endpoint, rather than unrelated roots at sampled parameters.

**Lean result.** The following turn-5 text compiled against the supplied library. It proves the half-parameter factorization and simplicity for **every** integer seed. It does not import the numerical certificate; no separate axiom audit was performed.

```lean
open Filter
open scoped Topology

theorem hurwitz_half_seed_factor {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s =
      (Complex.exp (Complex.log 2 * s) - 1) * riemannZeta s := by
  let Z := fun j : ZMod 2 => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
  have hfull : (2 : ℂ) ^ (-s) * (∑ j, Z j) = riemannZeta s := by
    simpa [Z, ZMod.LFunction, HurwitzZeta.expZeta_zero] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod 2) (s := s) (Or.inr hs))
  have hsum : (∑ j, Z j) = Z 0 + Z 1 := Fin.sum_univ_two _
  have hzero : Z 0 = riemannZeta s := by simp [Z, HurwitzZeta.hurwitzZeta_zero]
  rw [hsum, hzero] at hfull
  have hinv : Complex.exp (Complex.log 2 * s) * (2 : ℂ) ^ (-s) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_add]
    simp
  change Z 1 = _
  linear_combination Complex.exp (Complex.log 2 * s) * hfull -
    (riemannZeta s + Z 1) * hinv

theorem hurwitz_half_simple_seed {s : ℂ} (hre : s.re = 0)
    (hphase : Complex.exp (Complex.log 2 * s) = 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta s) s ∧
    Complex.log 2 * riemannZeta s ≠ 0 := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hre
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : riemannZeta s ≠ 0 := by
    intro h
    exact riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (1 - s).re by simp [Complex.sub_re, hre])
      (reflect_nontrivial_zero h hnt h1)
  have hlog : Complex.log 2 ≠ 0 := by
    intro he
    have h := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
    rw [he, Complex.exp_zero] at h
    norm_num at h
  refine ⟨by rw [hurwitz_half_seed_factor h1, hphase, sub_self, zero_mul],
    ?_, mul_ne_zero hlog hz⟩
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (Complex.log 2 * z) - 1)
      (Complex.log 2) s := by
    convert (((Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_id s).const_mul (Complex.log 2))).sub_const 1) using 1 <;> simp [hphase]
  have hp := hd.mul (differentiableAt_riemannZeta h1).hasDerivAt
  simp only [hphase, sub_self, zero_mul, add_zero] at hp
  have heq : HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) =ᶠ[𝓝 s]
      (fun z => (Complex.exp (Complex.log 2 * z) - 1) * riemannZeta z) := by
    filter_upwards [eventually_ne_nhds h1] with z hz1
    exact hurwitz_half_seed_factor hz1
  exact hp.congr_of_eventuallyEq heq

noncomputable def hurwitzHalfSeed (k : ℤ) : ℂ :=
  ((2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I

theorem hurwitz_half_integer_simple_seed (k : ℤ) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) (hurwitzHalfSeed k) = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta (hurwitzHalfSeed k)) (hurwitzHalfSeed k) ∧
    Complex.log 2 * riemannZeta (hurwitzHalfSeed k) ≠ 0 := by
  apply hurwitz_half_simple_seed
  · simp only [hurwitzHalfSeed, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero]
  · have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      simpa using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
    have hcancel : Real.log 2 * (2 * Real.pi * (k : ℝ) / Real.log 2) =
        2 * Real.pi * (k : ℝ) := by
      field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    rw [hurwitzHalfSeed, ← hl, ← mul_assoc, ← Complex.ofReal_mul, hcancel]
    push_cast
    ring
```

The counterexample search failed for these two seeds **because of endpoint symmetry and uniqueness, not loss of isolation**. Nothing established here controls the endpoints for all other seeds or shows that such branches exhaust the nontrivial Riemann zeros.
