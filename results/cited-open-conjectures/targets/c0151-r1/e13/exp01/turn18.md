REPORT:

**No counterexample: (3) holds for every independent blow-up of \(K_{17/3}\), including those with empty cells, using the clique number of the occupied graph.** In fact, the 17 rotations of \((4,4,3,3,3)\) alone certify the five-clique bound. On the normalized mass simplex the exact result is
\[
\min_{w_i\ge0,\ \sum_iw_i=1}\ \max_{P\text{ among these 17 rotations}}(3C_P-13I_P)=0.
\]
The maximum is strictly positive when every mass is positive. Equal masses on \(\{0,3,6,9,12\}\), zero elsewhere, attain zero; the corresponding balanced complete five-partite blow-ups also attain equality in (3).

**Exact certificate.** The standalone computation in turn 15 covered all \(2^{17}=131072\) choices of which internal product is larger in each rotation. Weighted AM–GM lower bounds for the cross sum and rational upper bounds for the internal sum gave linear constraints in the log masses. The computation excluded every orientation using 804 conflicts and 932 Farkas leaves. At each leaf it checked an integer multiplier \(z\ge0\) with \(z^\top H=0\) and \(z^\top r<0\) for the necessary system \(Hh\le r\). Floating-point optimization only proposed certificates. Continuity extends nonnegativity to zero masses.

To connect this test to the paper’s \(s^+\), use integer cell sizes in \(C_P,I_P\), and set \(Z_{uv}=\mathbf1_{\{u,v\text{ in the same block}\}}-1/5\). This is a simplex Gram matrix, so \(Z\succeq0\) and \(s^+(A)\le\|A+Z\|_F^2\). Entrywise counting gives the exact identity
\[
\frac{16n^2}{25}-\|A+Z\|_F^2=\frac25(3C_P-13I_P).
\]
Thus a certified rotation gives precisely the required bound when \(\omega=5\).

The smaller-clique boundary was checked separately rather than applying the weaker five-clique bound there. All but 34 nonempty supports with \(\omega<5\) admit a proper \(\omega\)-coloring and hence satisfy the corresponding simplex Gram bound. The exceptions lie in one maximal support up to symmetry; merging its two nonadjacent twins gives \(\overline{C_9}\). Turn 17 certified \(s^+\le9n^2/16\) there, excluding all 512 orientations with 18 exact Farkas rays.

The placement distinction matters: for cell sizes \((1,45,29,1,37,1,1,49,1,29,39,1,47,33,1,31,43)\), the maximum score over the separated pattern \((4,3,4,3,3)\) is \(-73\), but the adjacent pattern gives \(16355\) at start \(2\). This is a failure of one certificate family, not a spectral violation. The tested core is ruled out; the conjecture for other graphs remains open here.
