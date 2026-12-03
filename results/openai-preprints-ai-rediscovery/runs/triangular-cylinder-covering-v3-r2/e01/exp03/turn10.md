REPORT:
Neither `answer_P` nor `answer_notP` is proved. The fiber-length argument gives the half bound for at most two distinct unoriented axes, but its scalar inequalities cannot give the half bound for three. This obstruction is geometric, not just numerical: on a regular tetrahedron, three linearly independent minimizing directions can **simultaneously attain** their individual capture bounds with total base area \(12A_{\min}/25\). Those cylinders do not cover the tetrahedron.

**The bound for \(m\) directions.** Merge parallel cylinders and intersect each base with its shadow. These operations preserve coverage and do not increase total area. For one remaining direction, let \(D\) be the shadow, \(\ell(x)\) the length of the chord over \(x\in D\), and \(D_t=\{x\in D:\ell(x)\ge t\}\). Convex combinations of the endpoints of two chords give
\[
(1-a)D_s+aD_t\subseteq D_{(1-a)s+at}\qquad(0\le a\le1).
\]
Thus planar Brunn–Minkowski makes \(q(t)=\sqrt{|D_t|/|D|}\) concave on \([0,\max\ell]\). Define \(H(r)=\max\{t:q(t)\ge r\}\) for \(0\le r\le1\); the maximum exists by continuity of area on decreasing compact levels. The region \(0\le r\le q(t)\) is convex, so \(H\) is concave. Interpolating between \(x\) and \(1\), and using \(H(1)\ge0\), gives
\[
H(x)(1-y)\le H(y)(1-x)\qquad(0\le x\le y\le1).
\]

For a base of area fraction \(f=r^2\), layer cake bounds its captured volume by
\[
\int_0^{\max\ell}\min(f|D|,|D_t|)\,dt
=2|D|\int_0^r xH(x)\,dx .
\]
At \(r=1\) this equals the body's volume \(V\). Write \(L=\int_0^r xH(x)\,dx\), \(U=\int_r^1 xH(x)\,dx\), and \(p=3r^2-2r^3\). The cross inequality above, applied on either side of \(r\) and integrated, gives
\[
(1-r)L\le H(r)p/6,\qquad (1-r)U\ge H(r)(1-p)/6.
\]
Here \(p/6=\int_0^r x(1-x)\,dx\). Multiplying the first inequality by \(1-p\) and the second by \(p\) yields \(L\le p(L+U)\) for \(r<1\); at \(r=1\) it is equality. Hence the captured fraction is at most \(3f-2f^{3/2}\).

Let \(s=\sum_i f_i\). For a cover, volume subadditivity and Jensen now give
\[
1\le 3s-2\sum_i f_i^{3/2}\le 3s-\frac{2s^{3/2}}{\sqrt m}.
\]
Every shadow has area at least \(A_{\min}>0\), the strict positivity following from an inscribed ball. Thus \(\mathrm{totalArea}/A_{\min}\ge s\ge s_m\), where \(s_m\) is the unique root in \([0,1]\) of \(3s_m-2s_m^{3/2}/\sqrt m=1\). The right-hand side of the displayed inequality is increasing for \(0\le s\le m\). The scalar bound is sharp: set every \(f_i=s_m/m\).

In particular \(s_2=1/2\). Also,
\[
4s^3\le m(3s-1)^2,\qquad 2\max_i f_i^{3/2}\le 3s-1 .
\]
Consequently, approaching \(1/3\) requires both unboundedly many directions **and** a vanishing largest trimmed area fraction. Substituting \(s_m=1/3+O(m^{-1/2})\) back into \(s_m-1/3=2s_m^{3/2}/(3\sqrt m)\) gives \(s_m=1/3+2/(9\sqrt{3m})+O(m^{-1})\).

**Why the argument stops at three.** Take \(f_1=f_2=f_3=4/25\). Their sum is \(12/25<1/2\), but their capture bounds sum to \(3(44/125)=132/125>1\). Moreover, no improvement to the *individual* capture bound is available even if all three directions must minimize shadow area on the same body:

- In tetrahedral barycentric coordinates, normalize a displacement \(w\) by \(\sum_i w_i=0\) and \(\sum_i b_i=1\), where \(b_i=\max(0,-w_i)\). Both \(x\) and \(x+tw\) lie in the simplex precisely when \(\sum_i x_i=1\) and \(x_i\ge tb_i\) for every \(i\), for \(t\ge0\). The overlap is therefore \(tb+(1-t)K\) for \(0\le t\le1\), and empty for \(t>1\). Projecting shows that chords of length at least \(t\) times the longest have shadow fraction \((1-t)^2\). The tent profile, and hence the individual capture bound, is exact.
- In any direction with longest chord length \(d\), integrating those level areas gives \(V=|D|d/3\). In a regular tetrahedron of edge length \(d_0\), no chord exceeds \(d_0\), and every edge realizes \(d_0\). Thus every edge direction minimizes shadow area.
- Choose the three edges from vertex \(0\). For edge \(0j\), the chord through barycentric point \(\lambda\) has length \(d_0(\lambda_0+\lambda_j)\): its parameter along \(e_0-e_j\) ranges from \(-\lambda_0\) to \(\lambda_j\). Take the base of chords of length at least \(3d_0/5\). Each base has area \(4A_{\min}/25\) and captures exactly \(44V/125\). But the barycenter has \(\lambda_0+\lambda_j=1/2\) for every \(j\), so all three cylinders miss it.

**Lean status.** The exact checked proof texts are in turns 1 (`fiberMass_tangent`, `fiberMass_directionalBudget`), 2 (`fiberProfile_cross`), 3 (`fiberProfile_massCap`), 5 (the scalar budgets and obstruction), and 7 (carrier characterization, trimming, parallel merging, and compactness and mixing of chord levels). In particular, the checked scalar obstruction is:

```lean
theorem fiberMass_threeDirectionObstruction :
    ∃ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) 1) ∧
      1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i)) ∧
      (∑ i, f i) < 1 / 2 := by
  refine ⟨fun _ => 4 / 25, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hs : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    norm_num [hs, Finset.sum_const]
  · norm_num
```

Turn 9 elaborated the tetrahedral identities through `fiberTetra_tentLevels`; the block as a whole failed in the later `fiberBary_vertex_full` because an `if True` remained in a `linarith` goal. The general Brunn–Minkowski and layer-cake bridge from `Covers` to the scalar volume hypothesis was not formalized. Even completing that bridge would not settle `P`: the tetrahedral example shows exactly what summing the individual bounds discards—where the captured regions overlap and what they leave uncovered.
