REPORT:

**The strongest unconditional density bound established here is \(\kappa=0\).** With the definitions unchanged, the verified Lean proof is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

**The signed-curvature argument gives a finite-height inequality with the actual `simpleCriticalZeroCount T` on the right.** `SignedCurvature.mesh_identity` compiled in Turn 2. In Turn 5, `CurvatureLine.integral_le_count` and its dependencies elaborated before the later Hardy-function errors. Its Lean text, in the namespace and with the helpers from Turn 5, is:

```lean
theorem integral_le_count {n : ℕ} {u s : ℕ → ℝ} {T L : ℝ}
    {F V φ D : ℝ → ℝ} {P : ℝ → ℂ}
    (hu : StrictMono u) (ha : 0 ≤ u 0) (hb : u (n+1) ≤ T)
    (he : ∀ x, (F x : ℂ) = P x * riemannZeta (line x))
    (hP : Differentiable ℝ P) (hunit : ∀ t, P t ≠ 0)
    (hL : 0 < L) (hφ : ∀ x, φ x ∈ Icc 0 1)
    (hz : ∀ i < n, F (u (i+1)) = 0)
    (hs : ∀ i < n+1, ∀ x ∈ Ioo (u i) (u (i+1)), Real.sign (F x) = s i)
    (hF : ∀ x, HasDerivAt F (V x) x)
    (hW : ∀ x, HasDerivAt (fun t => φ t * squash L (V t)) (D x) x)
    (hD : Continuous D)
    (hint : ∀ i < n+1, IntervalIntegrable (fun x => Real.sign (F x) * D x)
      volume (u i) (u (i+1)))
    (hleft : φ (u 0) = 0) (hright : φ (u (n+1)) = 0) :
    -(∫ x in u 0..u (n+1), Real.sign (F x) * D x) ≤
      2 * (simpleCriticalZeroCount T : ℝ) := by
  rw [mesh_identity n u s L F V φ D (fun i _ => hu (Nat.lt_succ_self i))
    hz hs hF hW hD hint hleft hright]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply weighted_mesh_le_count (w := fun t => φ t * squash L |V t|)
    hu ha hb he hP hunit hF hz
  · intro t
    have hg := (le_abs_self (squash L |V t|)).trans (abs_squash_le_one hL _)
    calc
      _ ≤ φ t * 1 := mul_le_mul_of_nonneg_left hg (hφ t).1
      _ ≤ 1 := by simpa using (hφ t).2
  · intro t ht
    simp [ht, squash]
```

The sign of the jump is essential. Put \(g_L(v)=v/\sqrt{L^2+v^2}\) and \(W=\phi g_L(F')\). On a mesh interval with sign \(s_i\), the fundamental theorem of calculus gives \(-\int\operatorname{sign}(F)W'=s_i(W(u_i)-W(u_{i+1}))\). The endpoint terms vanish, so an interior zero \(r\) contributes **right sign minus left sign**, multiplied by \(W(r)\). If \(F'(r)\ne0\), the difference quotient has the sign of \(F'(r)\) sufficiently close to \(r\); hence the contribution is \(2\phi(r)g_L(|F'(r)|)\). If \(F'(r)=0\), the contribution vanishes regardless of the jump.

Each nonzero contribution therefore comes from a distinct simple zeta zero: since \(F=P\zeta\) along the line and \(P(r)\ne0\), a zero of \(F\) is a zero of \(\zeta\); if also \(\zeta'=0\), the product and chain rules give \(F'(r)=0\). `finite_selected` proves that the selected zeta zeros are finite by placing them in the support of the divisor on the compact line segment. Thus the injection into the set counted by `ncard` needs **no** hypothesis `0 < zeroCount T`.

For the test polynomial \(t(t-1)^2(t-2)^3\), the successive interval signs are \(+,-,-,+\). The derivative at \(0\) is \(-8\); the derivatives at \(1\) and \(2\) vanish. The signed integral is consequently \(16\phi(0)/\sqrt{L^2+64}\), including no contribution from the sign change at the triple root.

**What remains open in this attempt.** The completed-zeta reality and factorization lemmas `realCompleted_spec` and `realCompleted_factor` elaborated. The normalized Hardy specialization did not compile cleanly: `hardy_factor` stopped at a real-to-complex coercion, the norm differentiability lemma was applied incorrectly, and `gammaLine_diff` timed out. On paper the simplicity transfer for Hardy \(Z\) also follows without differentiating its phase: at a zero \(r\), divide \(|Z(r+h)|=|\zeta(1/2+i(r+h))|\) by \(|h|\) and take the limit to obtain \(|Z'(r)|=|\zeta'(1/2+ir)|\).

The detector is exact at finite height, but that does not supply the needed **lower** bound. Indeed, on a fixed interval one can choose a cutoff equal to one at every interior simple zero; as \(L\downarrow0\), the finite sum then tends to twice their count. What is missing is a zeta-specific estimate showing that the signed integral is eventually at least \(2(\kappa-\varepsilon)N(T)\) for some \(\kappa>0\). No such estimate was established.
