REPORT:

**Neither `answer_P` nor `answer_notP` was proved in Lean.** The mixed-axis search ruled out a counterexample on both the quarter and eighth meshes of the regular tetrahedron: even with all 13 directions pooled and fractional, nonsymmetric tile choices allowed, the exact optimum is \(\sqrt2\). For the six edge and four altitude directions, an exact volume certificate goes further: the same lower bound holds for **arbitrary Borel bases**, without a mesh restriction.

**Sharp target.** Let \(v_i\) be the four sign-triple vertices of product \(+1\). Each face has area \(2\sqrt3\) and outward normal \(-v_i/\sqrt3\). Summing projected face areas counts almost every shadow point twice, so the shadow area in unit direction \(u\) is \(\sum_i|v_i\cdot u|\). The four dot products sum to zero and their squares sum to \(4\). If their positive parts sum to \(s\), their negative parts have the same total magnitude, so \(4\le 2s^2\). Thus the shadow area is at least \(2\sqrt2\), with equality in an edge direction. The half-bound is therefore \(\sqrt2\).

Two opposite edge cylinders attain it. Take the tiles with \(\lambda_0+\lambda_1\le 1/2\) for one axis and those with \(\lambda_2+\lambda_3\le 1/2\) for the other. They cover because the two sums add to one. In either stationary coordinate pair the projected area element is \(4\sqrt2\,d\lambda_i\,d\lambda_j\), so each triangular base costs \(\sqrt2/2\).

**Exact pooled-mesh lower bound.** The following is the eighth-mesh dual certificate. Each record is \((n;a,b,c,d)\): normalize the last four entries to barycentric coordinates and distribute mass \(n/11520\) equally over their 24 permutations.

```text
 318; 23, 8, 7, 6      436; 27,20,19,18      573; 29,24,21,14
 792; 81,17, 5, 1     1485; 34, 9, 7, 2     1485; 56,29,18, 1
1485; 41,24,17, 2      302; 35,27,25, 1      893; 64,33, 9, 2
 928; 65,38,13, 4      204; 43,29,13, 3      912; 38,37,16, 1
 610; 57,27, 3, 1     1097; 47,34, 5, 2
```

The numerators sum to \(11520\), and the points are off the tile boundaries. The exact check was that for every tile \(t\), its incident mass is at most \(c_t=\operatorname{area}(t)/\sqrt2\). These comparisons use only rational arithmetic: for an edge tile, \(c_t\) is \(1/16\) times its polygon area in coordinates \((8\lambda_i,8\lambda_j)\); for a midpoint tile it is \(\sqrt2/128\); for an altitude tile it is \(\sqrt6/96\) times its polygon area in coordinates \((8(\lambda_i-\lambda_j),8(\lambda_j-\lambda_k))\) of the three non-axis vertices. The pooled computation checked 94 tile orbits, using rational lower bounds for the radical costs.

Consequently, integrating any fractional covering inequality against this unit mass gives \(1\le\sum_t c_t x_t\). Only the **dual mass** was symmetrized; the covering weights \(x_t\) need not be symmetric. The eighth mesh refines the quarter mesh, so this also excludes the quarter mesh. The two opposite edge bases attain the bound on both.

**Mesh-independent edge-plus-altitude result.** In barycentric volume coordinates \(d\lambda_1\,d\lambda_2\,d\lambda_3\), take a density depending only on the sorted tuple \(k=(\lfloor8\lambda_i\rfloor)_{i=0}^3\). In lexicographic order of nondecreasing tuples with \(0\le k_i<8\) and \(r=8-\sum k_i\in\{1,2,3\}\), its values are the following integers divided by \(527\):

```text
0,4152,583,2800,0,2525,5632,2518,1239,3524,4085,4232,3524,
1188,2800,4908,3475,2488,2012,3718,4200,3146,3623,3524,3621,2672
```

For one ordering of \(k\), the cell volume is respectively \(1,4,1\) divided by \(6\cdot8^3\) for \(r=1,2,3\), by simplex inclusion-exclusion. Multiplying by the number of distinct orderings and summing the weighted densities gives mass exactly one. The fiber bounds were checked as follows:

* **Edge:** Fix \(p=8\lambda_i,\ q=8\lambda_j\). With \(t\) the third scaled coordinate, integrate the density on \((p,q,t,8-p-q-t)\) over \(0\le t\le8-p-q\), dividing by \(8\). The result is affine on the triangles cut by integer levels of \(p,q,p+q\): between these cuts the order of the fiber breakpoints does not change. Checking the one-sided values at their integer corners gives at most \(4\), the normalized area Jacobian in unscaled shadow coordinates.
* **Altitude:** Sort the three non-axis coordinates and let \(p,q\) be their consecutive differences scaled by \(8\). The scaled fiber is \((8-p+q-3t,t+p,t,t-q)\) for \(q\le t\le(8-p+q)/3\). Its breakpoints occur when an entry is integral. Their order can change only on integer levels of \(p,q,p+q,p-q,2p+q,p+2q\). The fiber integral is continuous and affine between these lines; their intersections have denominators at most three by the pairwise determinants. At every such candidate in \(p,q\ge0,\ p+2q\le8\), summing the constant-density interval lengths and dividing by \(8\) gave at most \(209/128<\sqrt{8/3}\). The latter radical is the normalized area Jacobian in the unscaled difference coordinates.

Thus each of these ten axis projections sends the unit mass to a measure bounded by planar area divided by \(\sqrt2\). Summing over any covering family of those cylinders proves the claimed restricted lower bound.

**What remains open.** Neither volume-density search produced a certificate allowing arbitrary midpoint-axis bases. Failure of those density models does not imply a cheaper cover. The finite-mesh Lean attempt also did not compile: the mass-sum declaration `theorem mass_ok : (∑ j : Fin 14, (datum j).1) = 11520 := by decide +kernel` received no diagnostic, but the `capacity` definition had a parse error and `loads_ok` did not reduce. The certificates above are exact computations, not a Lean proof of the formal statement. The two tested meshes are exhausted as counterexample searches; finer midpoint tiles, other directions, and other bodies are not excluded.
