REPORT:

**\(\kappa=0\) is the largest unconditional constant established here.** With the definitions unchanged, the replacement theorem is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The axiom check for `Problem.answer` reported only `propext`, `Classical.choice`, and `Quot.sound`. The inequality holds at every height: for \(\varepsilon>0\), \((0-\varepsilon)N(T)\le 0\le N_0^*(T)\).

**What the contour method establishes.** Write \(F(z)=(z-r)^{m+1}g(z)\) locally, with \(g(r)\ne0\). Differentiating and cancelling on a punctured neighborhood gives
\[
(z-r)\frac{p(z)^2F'(z)^3}{F(z)}
=(z-r)^{2m}p(z)^2
 \frac{\big((m+1)g(z)+(z-r)g'(z)\big)^3}{g(z)}.
\]
The right side is analytic at \(r\). For \(m=0\) its value is \((p(r)F'(r))^2\); for \(m\ge1\) it vanishes to order at least two, so the *unscaled* integrand extends analytically and contributes no residue.

Suppose a complete list contains \(S\) simple real roots, \(C\) simple conjugate pairs, and total multiplicity \(M\) at nonsimple roots. For real \(p\), write \(A_i=p(r_i)F'(r_i)\) at each simple real root and \(B_j+iI_j=p(z_j)F'(z_j)\) at one representative of each simple pair. Adding conjugate residues gives the real form
\[
Q(p)=\sum_i A_i^2+2\sum_j(B_j^2-I_j^2).
\]
On a positive-definite subspace of dimension \(d\), the map \(p\mapsto(A,B)\) is injective: any vector in its kernel has \(Q(p)=-2\sum_j I_j^2\le0\). Hence \(d\le S+C\), and \(N=S+2C+M\) gives **\(2d+M\le N+S\)**. In particular, if for every \(\eta>0\) one eventually has \(d(T)\ge(1/2+\delta-\eta)N(T)\), taking \(\eta=\varepsilon/2\) gives the requested bound with \(\kappa=2\delta\).

**Sharpness and the missing estimate.** For the test polynomial \((X-1)(X-2)(X-3)(X^2+1)\), Lean verified an invertible real change of coordinates taking the residue sum to
\[
x_0^2+x_1^2+x_2^2+2x_3^2-2x_4^2.
\]
Thus its inertia is \((4,1)\), and \(2d-N=8-5=3\) certifies all three real roots. More generally, on real polynomials of degree \(<S+2C\), weighted evaluation at the simple roots is an isomorphism: a kernel polynomial vanishes at all \(S+2C\) distinct roots, and the domain and codomain have equal real dimension. So even the full positive index gives exactly \(2i_+-N=S-M\). A list consisting entirely of simple conjugate pairs attains \(i_+=N/2\) with \(S=0\). **The finite inequality is sharp; symmetry and the residue calculation alone cannot give a surplus.** I did not establish a contour-index estimate with any fixed \(\delta>0\) for \(\xi(1/2+iz)\), or a Lean identification of its rectangle integral with the finite form.

The supporting Lean proofs follow. The finite inequality and density transfer compiled in turn 2:

```lean
namespace ContourMoment

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {s c : ℕ}

def residueForm (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ)) (x : V) : ℝ :=
  (∑ i, (A x i) ^ 2) + 2 * ((∑ j, (B x j) ^ 2) - ∑ j, (I x j) ^ 2)

theorem positive_dimension_le (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x) :
    Module.finrank ℝ V ≤ s + c := by
  let L := A.prod B
  have hinj : Function.Injective L := by
    intro x y heq
    by_contra hne
    have hz : L (x - y) = 0 := by rw [map_sub, heq, sub_self]
    have ha : A (x - y) = 0 := congrArg Prod.fst hz
    have hb : B (x - y) = 0 := congrArg Prod.snd hz
    have hn : 0 ≤ ∑ j, (I (x - y) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp := hpos (x - y) (sub_ne_zero.mpr hne)
    simp [residueForm, ha, hb] at hp
    simp only [map_sub, Pi.sub_apply] at hn
    linarith
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem simple_count_bound (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x)
    {N M : ℕ} (hcount : s + 2 * c + M ≤ N) :
    2 * Module.finrank ℝ V + M ≤ N + s := by
  have hd := positive_dimension_le A B I hpos
  omega

theorem density_of_positive_dimensions (d : ℝ → ℕ) (δ : ℝ)
    (hcount : ∀ᶠ T in Filter.atTop,
      2 * d T ≤ zeroCount T + simpleCriticalZeroCount T)
    (hdim : ∀ η > 0, ∀ᶠ T in Filter.atTop,
      (1 / 2 + δ - η) * (zeroCount T : ℝ) ≤ d T) :
    SimpleCriticalLowerDensityAtLeast (2 * δ) := by
  intro ε hε
  filter_upwards [hcount, hdim (ε / 2) (half_pos hε)] with T hc hd
  have hc' : 2 * (d T : ℝ) ≤ (zeroCount T : ℝ) + (simpleCriticalZeroCount T : ℝ) := by
    exact_mod_cast hc
  linarith only [hc', hd]

end ContourMoment
```

The test diagonalization compiled in turn 4:

```lean
namespace ContourTest

noncomputable def F : Polynomial ℂ :=
  (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) *
    (Polynomial.X ^ 2 + 1)

def p (a : Fin 5 → ℝ) (z : ℂ) : ℂ :=
  (a 0 : ℂ) + z * ((a 1 : ℂ) + z * ((a 2 : ℂ) + z * ((a 3 : ℂ) + z * (a 4 : ℂ))))

noncomputable def residueSum (a : Fin 5 → ℝ) : ℝ :=
  let q := fun z : ℂ => (p a z * F.derivative.eval z) ^ 2
  (q 1 + q 2 + q 3 + q Complex.I + q (-Complex.I)).re

def coords (a : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![4 * (a 0 + a 1 + a 2 + a 3 + a 4),
    -5 * (a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3 + 16 * a 4),
    20 * (a 0 + 3 * a 1 + 9 * a 2 + 27 * a 3 + 81 * a 4),
    -20 * (a 0 - a 2 + a 4), -20 * (a 1 - a 3)]

def coordMap : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := coords
  map_add' a b := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring
  map_smul' t a := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring

theorem coordMap_injective : Function.Injective coordMap := by
  intro a b h
  have he (i : Fin 5) : coords a i = coords b i := congrFun h i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  norm_num [coords, Fin.isValue] at h0 h1 h2 h3 h4
  have hall : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4]
  obtain ⟨e0, e1, e2, e3, e4⟩ := hall
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem test_diagonalization :
    ∃ e : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ a,
      residueSum a = (e a 0)^2 + (e a 1)^2 + (e a 2)^2 +
        2 * (e a 3)^2 - 2 * (e a 4)^2 := by
  have hs : Function.Surjective coordMap :=
    LinearMap.injective_iff_surjective.mp coordMap_injective
  refine ⟨LinearEquiv.ofBijective coordMap ⟨coordMap_injective, hs⟩, ?_⟩
  intro a
  change residueSum a = (coords a 0)^2 + (coords a 1)^2 + (coords a 2)^2 +
    2 * (coords a 3)^2 - 2 * (coords a 4)^2
  have hd : F.derivative.eval 1 = 4 ∧ F.derivative.eval 2 = -5 ∧
      F.derivative.eval 3 = 20 ∧ F.derivative.eval Complex.I = -20 ∧
      F.derivative.eval (-Complex.I) = -20 := by
    norm_num [F, pow_two, Polynomial.derivative_mul, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
  obtain ⟨h1, h2, h3, hi, hni⟩ := hd
  norm_num [residueSum, h1, h2, h3, hi, hni, coords, Fin.isValue, p, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

end ContourTest
```

The local analytic identity compiled in turn 5:

```lean
namespace ContourLocal

open Filter Topology

theorem scaled_integrand_eq (m : ℕ) (u : ℂ) {r z b : ℂ} {g : ℂ → ℂ}
    (hg : HasDerivAt g b z) (hz : z ≠ r) :
    (z - r) * (u ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
      ((z - r) ^ (m + 1) * g z)) =
    (z - r) ^ (2 * m) * u ^ 2 * (((m : ℂ) + 1) * g z + (z - r) * b) ^ 3 / g z := by
  have ht : HasDerivAt (fun w : ℂ => w - r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  have hd : deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z =
      (z - r) ^ m * (((m : ℂ) + 1) * g z + (z - r) * b) := by
    calc
      _ = _ := ((ht.pow (m + 1)).mul hg).deriv
      _ = _ := by simp [pow_succ] <;> ring
  rw [hd, two_mul, pow_add (z - r) m m, pow_succ (z - r) m]
  by_cases hu : g z = 0
  · simp [hu]
  · have ht0 := sub_ne_zero.mpr hz
    have hm0 := pow_ne_zero m ht0
    field_simp [hu, ht0, hm0] <;> ring

theorem analytic_scaled_germ (m : ℕ) (r : ℂ) {p g : ℂ → ℂ}
    (hp : AnalyticAt ℂ p r) (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H r ∧
      H r = (if m = 0 then (p r * g r) ^ 2 else 0) ∧
      ∀ᶠ z in 𝓝[≠] r,
        (z - r) * (p z ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
          ((z - r) ^ (m + 1) * g z)) = H z := by
  let H := fun z : ℂ => (z - r) ^ (2 * m) * p z ^ 2 *
    (((m : ℂ) + 1) * g z + (z - r) * deriv g z) ^ 3 / g z
  refine ⟨H, ?_, ?_, ?_⟩
  · have ht : AnalyticAt ℂ (fun z : ℂ => z - r) r := by
      first | exact analyticAt_id.sub analyticAt_const | fun_prop
    have hc : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ) + 1) r := analyticAt_const
    have hb : AnalyticAt ℂ (fun z => ((m : ℂ) + 1) * g z + (z - r) * deriv g z) r :=
      (hc.mul hg).add (ht.mul hg.deriv)
    exact ((((ht.pow (2 * m)).mul (hp.pow 2)).mul (hb.pow 3)).div hg hu)
  · by_cases hm : m = 0
    · subst m
      simp [H] <;> field_simp [hu] <;> ring
    · have h2 : 2 * m ≠ 0 := by omega
      simp [H, hm, h2]
  · have ha : ∀ᶠ z in 𝓝 r, AnalyticAt ℂ g z := by
      first
      | exact hg.eventually_analyticAt
      | exact isOpen_analyticAt.mem_nhds hg
      | exact isOpen_setOf_analyticAt.mem_nhds hg
    have hz : ∀ᶠ z in 𝓝[≠] r, z ≠ r := self_mem_nhdsWithin
    filter_upwards [hz, ha.filter_mono nhdsWithin_le_nhds] with z hzr hzg
    exact scaled_integrand_eq m (p z) hzg.differentiableAt.hasDerivAt hzr

end ContourLocal
```
