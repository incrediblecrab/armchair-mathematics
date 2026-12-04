REPORT:

Neither `answer_P` nor `answer_notP` was proved. The seven-point configuration gives an exact **\(8/7\) gain over every singleton test on the same seven translation cells**. On the full tetrahedron, however, the strongest result came from singletons: an exact certificate reaches the half-area benchmark for the specified five-axis menu **under every invertible affine deformation of the tetrahedron and its axes**. This restricted geometric result is not a Lean proof of `P`.

### Exact gain attributable to one-fold coverage

Use barycentric coordinates on the diameter-one regular tetrahedron, with metric \(\|d\|^2=\sum_i d_i^2/2\) on differences, and put \(J=1/\sqrt2\). Its half-area benchmark is \(J/4\). Write \(E_i\) for the four barycentric coordinate vectors, and take
\[
H_1=E_3-E_1,\qquad H_2=E_1-E_0,\qquad H_3=E_3-E_2.
\]
For each point \((a,b,c)\) of the stated seven-point motif, take the center
\[
\lambda+k(aH_1+2bH_2+cH_3),\qquad
\lambda=(17,16,7,12)/52,\quad k=3/26.
\]
Translate all seven centers by the **same** uniform offset in \(C=\sum_i[-h/2,h/2]H_i\), where \(h=1/26\). All seven translated cells lie inside the tetrahedron: their coordinatewise lower bounds are \((4,8,0,10)/52\), and their barycentric sums are one.

In the \(H\)-basis, the five menu directions, up to sign, are
\[
(0,1,0),\quad(0,0,1),\quad(4,5,-1),\quad(1,0,-1),\quad(1,0,0).
\]
The following checks account for the whole projected cells, not just their centers.

* The numbers of distinct projected centers are respectively \(5,5,7,5,4\). Distinct projected cells have disjoint interiors. Indeed, for a center difference \(kz\) and a direction \(d\) in these coordinates, the separation in units of \(k\) is
  \[
  \min_t\|z-td\|_\infty
  =\max_{i<j:\,|d_i|+|d_j|>0}
       \frac{|d_i z_j-d_j z_i|}{|d_i|+|d_j|}.
  \]
  The identity follows by intersecting the scalar intervals for \(t\). Over the 21 pairs and five axes, the least nonzero value is \(1/3=h/k\) (exact check, turn 8).
* Give the offset law physical volume density \(1/h\) on \(C\), hence mass \(Jh^2\). A line in direction \(d\) cuts \(C\) in physical length at most \(h\|d\|_{\rm physical}/\max_i|d_i|\). The squared bounds in units of \(h^2\) are \(1,1,18/25,1,1\). Thus each distinct projected copy has density at most one. Merging coincident copies **before** charging gives projected counting measures dominated by planar area.
* No three motif points are collinear: a triple would have to be in one of the two \(c\)-layers, and neither layer contains a collinear triple. Four lines suffice along \(H_1\). The reward is therefore \(4Jh^2\). In fact four \(H_1\)-parallel cylinders with the four projected cells as bases cover the local union at exactly this cost.
* For **any** dominated singleton measure on this union, let \(m_i\) be its seven cell masses in cyclic order. Each consecutive pair has identical projected cells along its shared generator axis. That projected cell has area \(Jh^2\), so \(m_i+m_{i+1}\le Jh^2\). Summing gives \(\sum_i m_i\le 7Jh^2/2\). Equality is attained by putting half the offset law in every cell: at most two centers share a projection, and other projected cells have disjoint interiors.

Thus the singleton optimum is \(7/338\) of the full benchmark, versus \(4/169\) for the configuration. The ratio \(8/7\) is exact, but the improvement is local.

### Full benchmark for the five-axis menu

Use the ordered coordinate simplex \(0\le a\le b\le c\le1\), with vertices \(000,001,011,111\). The directions are
\[
d_1=(0,0,1),\quad d_2=(1,0,0),\quad d_3=(3,4,5),\quad
d_4=(0,1,0),\quad d_5=(1,1,0).
\]
Let its affine image have vertices \(V_0,\ldots,V_3\), linear part \(L\), and diameter normalized to one. Set
\[
x=|V_3-V_2|^2,\quad y=|V_2-V_1|^2,\quad z=|V_3-V_1|^2.
\]
A sufficient set of upper bounds on the five **parameterized** line integrals of a density is
\[
C(x,y,z)=\left(1,\frac{3-x}{2},\frac15+\frac{3x+y+3z}{250},
                     \frac{3-y}{2},\frac{3-z}{2}\right).
\]
To see this, the physical line integrals acquire factors \(|Ld_i|\). The first is at most one. For the three other edge directions use \(t^{-1/2}\ge(3-t)/2\). For the exceptional direction, \(Ld_3=(V_1-V_0)+(V_2-V_0)+3(V_3-V_0)\). Expanding the squared norm gives
\[
|Ld_3|^2
=5\sum_{j=1}^3 w_j |V_j-V_0|^2-(3x+y+3z)
\le25-(3x+y+3z),\qquad w=(1,1,3).
\]
The tangent bound \(t^{-1/2}\ge 1/5+(25-t)/250\) proves \(C_3|Ld_3|\le1\).

Turn 14 produced the following integer singleton certificates. The full numerator arrays and their checker are in that turn; these are exact inequalities, not rounded LP objectives.

| Metric corner \(xyz\) | Mesh \(N\) | Weight denominator | Maximum exceptional load |
|---|---:|---:|---:|
| 000 | 2 | 4 | \(1/5\) |
| 001, 010, 100 | 2 | 2 | \(1/5\) |
| 011 | 4 | 8 | \(311/1440\) |
| 101 | 4 | 4 | \(13/60\) |
| 110 | 4 | 12 | \(31/144\) |
| 111 | 6 | 24 | \(41/180\) |

Here the ordered simplex is tiled by tetrahedra of coordinate volume \(1/(6N^3)\); the density on a cell of weight \(w\) is \(Nw\). Each certificate has \(\sum w=3N^2/2\). The checker bounds the other four loads by the corresponding corner caps as well. In each line quotient the chord length of a cell is piecewise affine, with walls supported on projected mesh edges. The check enumerates intersections of the supporting lines and the one-sided limits at parallel facets. This bounds the density on every two-dimensional arrangement region; its boundary does not contribute planar area.

Mix the eight densities with the trilinear interpolation weights of \((x,y,z)\in[0,1]^3\). Their masses agree, and \(C\) is affine, so the mixture obeys all five caps even though the eight meshes need not coincide. Its physical mass is
\[
|\det L|\,\frac{\sum w}{6N^2}=\frac{|\det L|}{4}=\frac{3\,\mathrm{vol}(T)}2.
\]
Its five projected measures are dominated by area. Any cover using these axes therefore costs at least this mass. Projection along a diameter edge has area \(3\,\mathrm{vol}(T)\), by the tetrahedron determinant formula, so the mass is at least \(A_{\min}(T)/2\). This proves the claimed menu exclusion on paper. It does **not** permit adding arbitrary axes.

### Lean results and the obstruction

The complete successful Lean texts are in turns **11** (`motif_fiber_count`, `motif_translation_charge`, `motif_mixture_cover_bound`), **13** (`motif_collision_budget`, `motif_two_projection_injective`, `motif_fractional_charge`, `motif_seven_fractional_barrier`), **17** (`motif_clone_fractional_upper`, `motif_eventually_no_merges`, `motif_limit_test`), and **18** (`motif_limit_intensity`, `motif_projected_test_open`). In particular, turn 11 proves the mixture inference for the problem's actual `Cylinder`, `Covers`, Hausdorff measure and `totalArea`: the pointwise line-cover reward is integrated against each translation law, then the distinct projected-tag charges are summed and bounded by the base measures. No convexity assumption on a cylinder base is needed.

A useful checked obstruction, with the helper lemmas from the same successful turn 13, is:

```lean
theorem motif_seven_fractional_barrier {m : ℕ} (u : Fin m → Space)
    (hn : ∀ i j, i ≠ j → ∀ t : ℝ, u i ≠ t • u j)
    (s : Finset Space) (hs : s.card = 7) (g : Fin m → Space → ℝ)
    (hg : ∀ i p, g i p ≤ 1/7)
    (hcov : ∀ x ∈ s, 1 ≤ ∑ i, g i (projection (u i) x)) :
    4 ≤ ∑ i, ∑ p ∈ s.image (projection (u i)), g i p := by
  have hb := motif_collision_budget (fun i => projection (u i))
    (fun i j h => motif_two_projection_injective _ _ (hn i j h)) s
  have hc := motif_fractional_charge (fun i => projection (u i)) g s (1/7) hg hcov
  rw [hs] at hb hc
  have hL : (∑ i, (7 - (s.image (projection (u i))).card)) ≤ 21 := by omega
  have hR : ((∑ i, (7 - (s.image (projection (u i))).card) : ℕ) : ℝ) ≤ 21 := by
    exact_mod_cast hL
  linarith only [hR, hc]
```

The constant comes from the 21 unordered pairs: a pair can merge on at most one unoriented axis. Before merging, a fractional cover charges the seven points at least seven. If every directional price is at most \(1/7\), merging can remove at most \(21/7=3\). Such prices already pay the full reward four.

There is also a limitation for a **fixed** random finite-configuration law tested against an accumulating sequence of pairwise nonparallel axes \(v_n\to u\). On each realization only finitely many indices can merge a pair. For a relatively open \(O\subset u^\perp\), use \(A_n=\pi_{v_n}O\) for sufficiently large \(n\). These sets are relatively open in \(v_n^\perp\), since the projection between the two planes is then invertible, and \(\operatorname{area}(A_n)\le\operatorname{area}(O)\) by contraction. If \(\pi_u x\in O\), the intersection of \(x+\mathbb Rv_n\) with \(u^\perp\) converges to \(\pi_u x\), so \(\pi_{v_n}x\in A_n\) eventually. Hence Fatou's lemma bounds the expected **unmerged** point count over \(O\) by its area. Turns 17–18 compiled the finite-set, limiting-integral and open-test ingredients. The assembled `motif_accumulating_axis` in turn 19 **did not compile**: the normalized Hausdorff-measure monotonicity tactic selected a false subset subgoal, and the later continuity proof timed out. The limit argument does not rule out laws chosen separately for finite menus.

**Assessment.** The line is productive for fixed menus, and the local gain survives comparison with *all* singleton measures, not just a discretized LP. It did not yield a global gain: the 89,940 eroded-grid placements in turn 1 had no violated motif column, and the matching-tight motif searches on full symmetric meshes through \(N=20\) found no strict improvement in the tested menus. A proof of `answer_P` still needs a benchmark-sized certificate for arbitrary bodies and finite menus, or a reason those cases reduce to the certified ones. Failure to find such a certificate provides no cylinder cover witnessing `answer_notP`.
