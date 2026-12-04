REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The bounded-exponent abelian orbit case does close.** Let \(q\ge1\) annihilate the group, let \(b\) be its doubling bound, and put \(K=1+3(q-1)b\). For any \(n\) with \(2^n\ge4K\), the orbit embeds into \(\mathbb R^{b^n}\) with distortion at most \(8K\). Neither bound depends on the orbit size or its Hilbert realization.

**Lean status.** Turn 4 compiled `AbelianOrbit.finite_group_chart` and its transfer `AbelianOrbit.finite_orbit_embedding` to the exact predicate `AdmitsBiLipschitzEmbedding S (b^n)`, without `sorry`. The group theorem was:

```lean
theorem finite_group_chart [Finite G] {b q n : ℕ} (hc : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (hn : 4 * orbitK b q ≤ (2:ℝ)^n) :
    ∃ f : G → EuclideanSpace ℝ (Fin (b^n)), ∀ x y : G,
      ‖x-y‖ ≤ 2 * orbitK b q * ‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  let H (r : ℝ) : AddSubgroup G := AddSubgroup.closure {a : G | ‖a‖ < r}
  have hin (r : ℝ) (_ : 0 < r) (x : G) (hx : ‖x‖ < r) : x ∈ H r :=
    AddSubgroup.subset_closure hx
  have hout (r : ℝ) (hr : 0 < r) (x : G) (hx : x ∈ H r) : ‖x‖ < orbitK b q * r :=
    ball_closure_bound hc hq hexp r hr x hx
  apply chart_from_filtration (b^n) (orbitK b q) (by unfold orbitK; positivity) H hin hout
  intro r hr
  apply parent_digits hc n r hr (H r) (H (4*r)) (hin r hr)
  intro x hx
  calc
    ‖x‖ < orbitK b q * (4*r) := hout _ (by positivity) x hx
    _ = (4 * orbitK b q) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hr.le
```

**Why the bound holds.** Write \(A=B(0,r)\) and \(H(r)=\langle A\rangle\). Cover \(B(0,2r)\) by at most \(b\) translates \(c+A\), discarding those that miss the ball. Each remaining center satisfies \(\|c\|<3r\). Since \(A+A\subseteq C+A\), induction gives \(mA\subseteq(m-1)C+A\) for \(m\ge1\). The ball is symmetric and contains zero, so these sumsets exhaust \(H(r)\). Commutativity and \(qc=0\) allow the multiplicity of each center to be reduced modulo \(q\). Thus every element of \(H(r)\) is a sum of at most \((q-1)b\) centers and one element of \(A\), giving
\[
B(0,r)\subseteq H(r)\subseteq B(0,Kr).
\]
In particular, for the infimum \(\rho\) of maximum chain steps, \(\rho\le d\le K\rho\): a chain of step at most \(t\) has displacement in \(H(t+\varepsilon)\) for every \(\varepsilon>0\). Concatenation gives the ultrametric inequality.

To build the chart, \(H(4r)\subseteq B(0,2^nr)\) is covered by at most \(b^n\) translates of \(B(0,r)\). Each translate lies in a single \(H(r)\)-coset. Label the occupied cosets by distinct scaled standard basis vectors at pairwise distance \(3r\). If the chart on \(H(r)\) has image diameter at most \(r\), translate each coset back to \(H(r)\), apply that chart, and add its label. Within a coset both distance estimates are inherited. Across cosets the original distance is in \([r,4Kr)\), while the image distance is in \([2r,4r]\) by the triangle and reverse triangle inequalities. This preserves the stretches \([1/(2K),4]\) and gives image diameter at most \(4r\) for the next step. For a finite group, start with \(H(r)=\{0\}\) and stop when the subgroup contains the whole group.

**Infinite groups.** Turn 5 separately compiled `OrbitExhaustion.global_chart_from_filtration` without a finiteness hypothesis. For finitely many tested pairs, choose \(\delta>0\) below every positive tested distance. Start with the constant chart on \(H(\delta/K)\): all its pair distances are strictly below \(\delta\). The same induction preserves the upper bound everywhere and the lower bound for distances at least \(\delta\). Stop once all tested endpoints are included, pin the chart at zero, and extend by zero outside that subgroup. The resulting point values lie in the compact balls \(\overline B(0,4\|x\|)\). The pair inequalities are closed in the product of those balls, so finite feasibility gives a single global chart. Turn 4’s `ball_closure_bound`, `parent_digits`, and `simplex_tags` supply the hypotheses; this infinite-group specialization follows by composition, but was not submitted as a combined Lean theorem.

**Limit of the attack.** An abelian isometric orbit inherits its translation-invariant metric on the group modulo the stabilizer. An arbitrary doubling Hilbert subset need not have that structure, or even admit a comparable chain ultrametric: on a line segment, subdivision makes \(\rho\) zero between distinct endpoints. Thus the result rules out bounded-exponent abelian orbits as counterexamples, but the subgroup argument does not extend to `Problem.P`.
