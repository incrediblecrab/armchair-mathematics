REPORT: Neither `answer_P` nor `answer_notP` was proved. The strongest result is a **Lean-checked 13-direction lattice inequality**. Combined with a shifted-lattice argument, it rules out a strict counterexample for the regular tetrahedron and a neighborhood of its affine shapes, with arbitrary Borel bases in those directions. The geometric conclusion is not an end-to-end Lean theorem.

**What Lean checked.** Let \(X_N=\{p\in\mathbb N^4:\sum_jp_j=N\}\), for \(N\in\{19,20,21\}\). Use the 13 unoriented directions given by permutations, up to sign, of
\[
(1,-1,0,0),\qquad (1,1,-1,-1),\qquad (3,-1,-1,-1).
\]
If a collection of lines covers \(X_N\), and \(e,m,f\) count its lines of these three types, respectively, then
\[
10e+7m+4f\ \ge\ 10\left\lfloor (N+2)^2/4\right\rfloor.
\]
The three thresholds before multiplication by 10 are \(110,121,132\). The complete compiling Lean text, including all site weights, is **turn 16**. Its concluding theorem is:

```lean
theorem lattice22_lines (N : ℕ) (hN : N = 19 ∨ N = 20 ∨ N = 21)
    (L : Finset Line) (h : ∀ p : Point, p.length = 4 → p.sum = N →
      ∃ l ∈ L, chart N l.1 p = l.2) :
    10 * ((N+2)^2 / 4) ≤ ∑ l ∈ L, capFor 10 7 4 l.1 := by
  have aux (e m f t : ℕ) (w : List ℕ) (hh : check N e m f t w = true) :
      t ≤ e * (∑ l ∈ L, capFor 1 0 0 l.1) + m * (∑ l ∈ L, capFor 0 1 0 l.1) +
        f * (∑ l ∈ L, capFor 0 0 1 l.1) := by
    rw [← priceSum]
    exact certified_cut N e m f t w hh L h
  rw [priceSum]
  apply integer_cut
  rcases hN with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, aux _ _ _ _ _ checked19⟩
  · exact Or.inr (Or.inl ⟨rfl, aux _ _ _ _ _ checked20a, aux _ _ _ _ _ checked20b⟩)
  · exact Or.inr (Or.inr ⟨rfl, aux _ _ _ _ _ checked21⟩)
```

The certificate does not trust the LP solver. For each row below, Lean checked the total site weight and the maximum weight on every line of each type using `decide +kernel`. Covering all sites therefore gives \(q_e e+q_m m+q_f f\ge W\). At \(N=20\), both cuts are needed in the supplied proof.

| \(N\) | \(q_e\) | \(q_m\) | \(q_f\) | \(W\) |
|---:|---:|---:|---:|---:|
| 19 | 30002 | 21001 | 12001 | 3299988 |
| 20 | 30003 | 19414 | 12354 | 3608328 |
| 20 | 10000002 | 7073172 | 3902440 | 1209523908 |
| 21 | 3002 | 2101 | 1201 | 396036 |

**Geometric consequence.** Let the tetrahedron have vertices \(v_j\), volume \(V\), and diameter \(D\). For each of the 13 primitive barycentric directions \(w_i\), write \(u_i=\sum_j w_{ij}v_j\). Let \(A_i\) be the area of the union of the bases in that direction, trimmed to the tetrahedron’s shadow. Write \(c_i=1,7/10,2/5\) for the three line types. The resulting bound is
\[
\boxed{\displaystyle \sum_i c_i\|u_i\|A_i\ \ge\ \frac{3V}{2}.}
\]

Here is the transfer argument:

1. Use reference coordinates \(0\le Z\le Y\le X\le22\), with a uniform lattice shift \((x,y,z)\in[0,1)^3\). Put \(r=\mathbf1_{x<y}\), \(s=\mathbf1_{y<z}\), and \(N=21-r-s\). Each \((a,b,c,d)\in X_N\) gives the shifted site
   \[
   (X,Y,Z)=(b+c+d+r+s+x,\ c+d+s+y,\ d+z).
   \]
   Indeed \(s+y\ge z\), \(r+x\ge y\), and \(X=21-a+x<22\). Differences of sites have the same linear barycentric coordinate map for every shift. Thus each line counted by `chart` corresponds to one physical lattice line: the chart records two coordinates constant along the line, whose common kernel on the sum-zero subspace is the nominated direction.
2. Every sampled site lies in a covering cylinder. Count each projected lattice point lying in the trimmed base union once per direction. These counts cover the sample, so their \(c_i\)-weighted sum is at least \(\lfloor(N+2)^2/4\rfloor=132-11(r+s)\). The expectation is **121**, since \(\Pr(x<y)=\Pr(y<z)=1/2\); the comparisons need not be independent.
3. The physical lattice has covolume \(6V/22^3\). Its primitive vector along direction \(i\) is \(u_i/22\). Extending that primitive vector to a lattice basis shows that the projected lattice has fundamental area \(6V/(484\|u_i\|)\): the three-dimensional fundamental volume is this area times the primitive vector length. A uniform shift projects to a uniform shift modulo the projected lattice. Integrating the base indicator over its translated fundamental cells gives expected count \(484\|u_i\|A_i/(6V)\). Taking expectations in step 2 proves the boxed inequality.
4. For a tetrahedron, \(A_{\min}=3V/D\). Indeed, for a unit spatial displacement with barycentric derivative \(w\), the sum of the positively oriented facet projection areas is \(3V\sum_j(w_j)_+\): each facet area times its opposite altitude is \(3V\). Writing \(\tau=\sum_j(w_j)_+\), the displacement is \(\tau\) times a difference of two convex combinations of vertices, so \(1\le\tau D\). A longest-edge direction attains equality.

Consequently, \(c_i\|u_i\|\le D\) in all used directions suffices for the requested half bound. For a regular tetrahedron the three primitive lengths are \(D,\sqrt2D,\sqrt6D\). In particular, if \(E,M,F\) denote its three total base areas, the argument gives
\[
E+\frac{7\sqrt2}{10}M+\frac{2\sqrt6}{5}F\ \ge\ \frac12 A_{\min}.
\]
Both nonedge coefficients are strictly below one. Thus equality in the ordinary half bound requires zero spending on midpoint and face-normal directions. The strict margins also explain why the exclusion persists for nearby affine shapes.

**Joint partition–metric search.** The seam-aligned symmetric mesh at \(n=8\) has 848 tetrahedral cells. Exact integer-flow bounds, with rational cost-grid rounding, excluded a strict improvement for **every** assignment of these cells to the 13 axes and **every** affine metric. The reduction used \(1/x\ge(3-x^2)/2\), since \((x-1)^2(x+2)\ge0\). For fixed projected-union areas, this gives a lower bound affine in the six normalized squared edge lengths. All 11 symmetry classes of binary vertices of the edge-length cube passed at \(n=8\). The general reduction `metric_vertex_reduction` compiled in **turn 12**; the mesh-specific checks were exact Python computations, not Lean proofs. Finer-mesh searches found no strict counterexample, but did not give the same exhaustive exclusion.

**What remains open.** Turn 19 did not compile as a whole: `target_slice` stopped at a `lintegral_add_left` rewrite. More importantly, the chart-to-projected-Hausdorff-area transfer above was not assembled in Lean. Even completing that transfer would leave arbitrary axes, affine shapes outside the length bounds, and general convex bodies untreated. Cheap covers of individual lattice shifts are not covers of a tetrahedron. This line rules out a concrete class of candidate counterexamples; it does not decide \(P\).
