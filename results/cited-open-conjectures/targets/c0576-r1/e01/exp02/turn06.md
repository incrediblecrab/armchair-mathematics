REPORT:

**No counterexample.** The exhaustive search found no negative signed Euler characteristic among **5,695,192** labelled big and nef inputs. The symbolic bounds also rule out a counterexample for **every** \(n\ge2\) and all nonnegative integral additive penalties in the proposed two-hub family, using the supplied nef tests and Euler polynomial. This excludes the hypothesis, not a counterexample from another family.

| Leaves \(n\) | Exhaustive range of \(a\) | Big and nef | \(P(1)=0\) | \(P(1)<0\) |
|---:|---:|---:|---:|---:|
| 2 | \(1\)–\(12\) | 4,983,379 | 36,193 | 0 |
| 3 | \(1\)–\(7\) | 561,375 | 20,979 | 0 |
| 4 | \(1\)–\(5\) | 150,438 | 18,518 | 0 |

**Equality survives asymmetric perturbations.** Let the hub edge have penalty \(h\in\{0,1,2\}\), and independently choose both spoke penalties \(u_i,v_i\in\{0,1\}\) at every leaf. Set \(b_o=O\), all other \(b_i=0\), and \(a=O+2\), where \(O\ge\max(0,h+\sum u_i-2,h+\sum v_i-2)\). The cover assigning one unit to each hub certifies the first nef test; the bound on \(O\) gives the second. Exactly,
\[
P(1)=0,\qquad V=8+12O-h^3-\sum_i(u_i+v_i).
\]
This recovers \(V=10n-5\) at the seed. In contrast, taking \(a=k\ge3\), all \(b_i=0\), and only the hub edge nonzero with penalty \(k\) gives \(P(1)=-\binom{k-1}{2}\), but **\(V=0\)**. Thus the negative values can be arbitrarily large in magnitude without violating the conjecture.

**All-parameter exclusion.** Write \(k=a-\sum b_i\), \(C_j(x)=\binom{x}{j}\) as a polynomial, \(A=C_2(k-1)\), and \(s_{ij}=0\) on nonedges. Let \(R_i\) be the mass \(b\) outside vertex \(i\) and its neighbors. The nef tests give \(\sum_j s_{ij}\le k+R_i\), and disjoint edge penalties sum to at most \(k\). Exact expansion gives
\[
P(1)=C_3(k-1)-\sum_e C_3(s_e)
+\sum_i b_i\left(A-\sum_j C_2(s_{ij})\right)
+\sum_{i<j}(k-1-s_{ij})b_i b_j+e_3(b),
\]
where \(e_j\) denotes an elementary symmetric polynomial. For \(k=0\), all edges vanish, \(V=6e_3(b)\), and \(P(1)=-1+e_1-e_2+e_3\). If \(V>0\), writing three positive entries as \(1+x,1+y,1+z\) gives an expansion with nonnegative coefficients.

For \(k\ge1\), first reduce to coordinatewise minimal feasible \(b\), holding \(k,s\) fixed. Increasing \(b_i\) cannot lower \(P(1)\) if its incident weights are at most \(k-1\): their total \(C_2\)-cost is at most \(A+(k-1)R_i\). Indeed, at row sum at most \(k\) the cost is at most \(A\), and each excess unit costs at most \(k-1\). The nonneighbor terms in the increment pay the excess.

If \(s_{ij}=k\), let \(U\) be all mass off \(i,j\), and \(N=U-R_i\). The increment at \(i\) is exactly
\[
(U-1)(k-1+b_j)+e_2(b_{\rm off})
-\sum_{v\ne i,j}\bigl[C_2(s_{iv})+s_{iv}b_v\bigr].
\]
If another incident weight is positive, then \(R_i\ge1\); the subtracted sum is at most \((k-1)(R_i-1)+kN\), while \(e_2(b_{\rm off})\ge R_iN\). Thus the increment is nonnegative. If no other incident weight is positive, the same conclusion holds for \(U\ge1\). The exception \(U=0\) forces a single positive edge and gives \(V=0\). For that single-edge pattern, any big input has an outside unit; starting with just that unit gives \(P(1)=0\), after which the increments are nonnegative.

It remains to bound \(P(1)\) at a minimal \(b\). Write \(O=b_o\), \(C=\sum_{\rm leaves} b_i\), and \(B=O+C\); minimality forces both hub masses to vanish. At most one leaf \(i\) has \(u_i+v_i>k\), by the disjoint-edge test. If \(C>0\), only other leaves carry mass, and \(O<u_i+v_i-k\). For each such leaf \(j\), the hub row and disjoint-edge bounds give \(u_j<v_i\) and \(u_j\le k-v_i\), hence \(u_j\le\lfloor(k-1)/2\rfloor\); likewise for \(v_j\). Therefore \(C_2(u_j)+C_2(v_j)\le A/2\). The mass is supported on independent vertices, so
\[
P(1)\ \ge\ C_3(k-1)-\sum_e C_3(s_e)+A(O+C/2).
\]

Let \(t=\max_e s_e\). Three bounds finish the certificate:

1. If \(t\le2\), every edge cubic vanishes.
2. If \(3\le t\le k-3\), multiply each fractional-cover inequality by \(s_e\) and sum to obtain \(\sum_e s_e^2\le k(k+B)\). On this range \(C_3(s)/s^2\le C_3(k-1)/k^2\), and \(C_3(k-1)/k\le A/2\). Thus the cubic cost is at most \(C_3(k-1)+AB/2\).
3. Otherwise \(t=k-q\ge3\) with \(q=0,1,2\). Edges disjoint from a largest edge have zero cubic cost. Its two residual endpoint rows have sums at most \(q+O,q+B\). In either row, \(d=\max(1,q)\) units are free before charging the cubic cost at \(A/2\) per unit: this follows from \(C_3(s)\le(s-d)A/2\) for \(3\le s\le t\). For \(q=1,2\), the residual charge is at most \(A(O+C/2)\), and \(C_3(t)\le C_3(k-1)\). For \(q=0,\ O\ge1\), the two free units save precisely the extra \(C_3(k)-C_3(k-1)=A\). For \(q=0,\ O=0,\ B>0\), the hub residual row vanishes and no mass-carrying leaf meets a positive edge. The full \(AB\) is therefore available, covering both the extra \(A\) and the residual charge of at most \((B-1)A/2\). The remaining \(B=0\) case is the nonbig single saturated edge.

Hence every big input in this additive-height family has \(P(1)=-\chi_M([L_D^{-1}])\ge0\).
