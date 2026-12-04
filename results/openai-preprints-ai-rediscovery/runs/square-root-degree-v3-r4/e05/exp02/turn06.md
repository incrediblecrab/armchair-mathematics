REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The affine-cover inequality compiled in Lean. The sharp maximum of the minimum cover charge over all six-input Boolean gates of degree at most three is **\(11/4\) for affine flats** and **\(5\) for axis-aligned flats**. These extrema are exact computational results, not Lean theorems.

| Gate mask, in the displayed orientation | Minimum affine charge | Minimum axis-aligned charge |
|---|---:|---:|
| `0x8007135715371ffe` | \(11/4\) | \(69/16\) |
| `0x742e1db8e2478bd1` | \(0\) | \(5\) |

**Lean result.** For an exact fractional monochromatic cover, put \(p_k=w_k|A_k|/2^n\) and \(m_k=\mathbb E[T\mid A_k]\). The pointwise cover equations imply that mixing the uniform laws on \(A_k\) with probabilities \(p_k\) gives the uniform cube law. Consequently
\[
\sum_k p_k\bigl(n-\operatorname{Var}(T\mid A_k)\bigr)=\sum_k p_km_k^2.
\]
If \(z_k\) is the Boolean value on \(A_k\), then \(L=\sum_k p_kz_km_k\). Cauchy–Schwarz gives \(L^2\le\sum_kp_km_k^2\), since \(\sum_kp_kz_k^2=1\). This does not require the sets to be affine or disjoint. The compiled cube theorem, with the helpers from turn 5 in `Problem.FlatCharge`, is:

```lean
theorem singleton_cover_bound {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Finset (Cube (Fin n))) (w : κ → ℝ) (hn : ∀ k, (A k).Nonempty)
    (hw : ∀ k, 0 ≤ w k) (hc : ∀ x, (∑ k, if x ∈ A k then w k else 0) = 1)
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (z : κ → ℝ)
    (hz : ∀ k x, x ∈ A k → f x = z k) :
    (singletonSum f)^2 ≤ ∑ k, mass (A k) (w k) * ((n : ℝ) - varOn (A k) total) := by
  have e : (fun x => (f x)^2) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  rw [singleton_id]
  simpa only [e, total_second, avg_const, one_mul] using
    monochromatic_bound A w hn hw hc f total z hz
```

**Exact certificate for the worst affine gate.** Let \(F=\texttt{0x8007135715371ffe}\), with \(f(x)=1-2F_x\). It is balanced, has degree \(3\), and has \(L=-3/2\). Use these two monochromatic affine planes, with points written as integers:
\[
\{0,29,46,51\},\qquad \{63,6,17,40\}.
\]
Each has four distinct points with XOR zero and mean \(T=0\). After removing them, the \(f=-1\) class has six points with \(T=4\), twelve with \(T=2\), and ten with \(T=0\); the other class has the negated multiset. Pair smallest with largest within each class. Every pair is an affine line. In the first class this gives six pairs of type \((4,0)\), four of type \((2,0)\), and four of type \((2,2)\). Their total unnormalized charge \(\sum_A |A|m_A^2\) is \(6\cdot8+4\cdot2+4\cdot8=88\). The other class costs the same, giving \(176/64=11/4\).

For a matching dual certificate, give point \(x\) weight
\[
y(x)=-2-3f(x)T(x)+8\,\mathbf1_{\{0,63\}}(x).
\]
On a monochromatic affine flat \(A\), let \(k=f(A)m_A\) and let \(e\) count its endpoints from \(\{0,63\}\). The dual constraint \(\sum_{x\in A}y(x)\le |A|m_A^2\) is equivalent to
\[
(k+1)(k+2)\ge 8e/|A|.
\]
Every coordinate on an affine flat is fixed or balanced, so \(k\) is an integer. This proves the constraint if \(e=0\). The endpoints have opposite colors, so otherwise \(e=1\). At either endpoint all fixed coordinates contribute positively to \(k\), hence \(k\ge0\), enough for \(|A|\ge4\). An endpoint line has \(k\ge1\), since its other point is not the opposite endpoint; an endpoint singleton has \(k=6\). Thus every constraint holds. The dual sum is \(-128-3(64L)+16=176\), proving optimality. Opposite-rank pairing *without* the two planes costs \(23/8\): the planes give a strict improvement.

**Axis comparison.** For \(F\), axis-dual weights by Hamming layer are \((6,2,4,6,4,2,6)\), summing to \(276\) over the cube. Singletons and edges satisfy the dual inequality since their average weights are at most \(6\) and \(5\). A square starting at layer \(j\) meets layers \(j,j+1,j+1,j+2\); only \(j=2\) could give average weight above \(4\), but layers \(2\) and \(4\) have opposite colors. There is no monochromatic axis three-cube: its layer interval contains either layers \(0,1\), layers \(2,4\), or layers \(5,6\), of opposite colors. The integral primal partition listed in turn 3 uses four singletons, six edges, and twelve squares, attaining \(276/64=69/16\).

For the axis maximizer `0x742e1db8e2478bd1`, there is no monochromatic axis square, and each point has three monochromatic neighbors. Constant point weight \(5\) is dual feasible; assigning weight \(1/3\) to every monochromatic axis edge is primal feasible and attains \(5\). In the displayed orientation its affine optimum is instead zero: take the two flats with point-set masks `0x1428142882418241` and `0x8181424218182424`, then pair opposite \(T\)-values within each residual color. Every piece has mean zero.

**Scope of the catalogue result.** Writing a gate as \(u+z(v-u)\) shows that a degree-at-most-three gate extends by one variable precisely when both cofactors have degree at most three and their cubic parts agree. Exhausting these extensions up to input negations, permutations, and output negation gave 578 six-input classes, 322 with all six inputs essential. Each axis LP had its primal cover equations, dual inequalities, and equality of objectives checked in rational arithmetic; 462 classes had axis optimum greater than \(3\).

For affine covers the direction of \(T\) matters. The computation checked 32 input translations per representative, since simultaneous reversal negates \(T\) without changing squared means. Of the \(578\cdot32=18{,}496\) cases, opposite-rank monochromatic pairing alone gave charge **strictly below \(11/4\)** in all but one. The exception maps to the displayed orientation of \(F\), where the two-plane certificate attains \(11/4\). This certifies the catalogue maximum without claiming individual affine LP optima for all 18,496 cases.

The axis-aligned target “charge at most degree” therefore fails already at degree three. The affine target survives this catalogue, with an explicit operation that helps: absorb an extreme point and three same-color points into a zero-mean plane before pairing the remainder. What is missing is a bound on the resulting charge, or on the cost of any other affine cover, in terms of degree for unbounded arity.
