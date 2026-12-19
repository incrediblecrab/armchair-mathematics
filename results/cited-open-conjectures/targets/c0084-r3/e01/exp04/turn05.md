REPORT:

**None of the three proposed families contains a counterexample, for any allowed parameter.** The exact integer computation covers the unbounded parameter ranges. This rules out the search hypothesis, not a counterexample elsewhere.

| Family | Result for \(x\in M_J\), \(x\le w\), \(q_w(x)=0\) |
|---|---|
| Period 3, first family, \(a>b\) | No upward reflection neighbor has positive defect. |
| Period 3, first family, \(a=b\) | Whenever an upward neighbor has positive defect, a maximal upward neighbor obtained by reflecting positions \(1,3\) has positive defect. |
| Period 3, second family, \(m\ge1\) | No upward reflection neighbor has positive defect. |
| Period 4, \(a>b\ge1\) | No upward reflection neighbor has positive defect. |

The \(a=b\) case gives an explicit detection rule. Write \(x_i=\pi_i+3h_i\), with \(\pi\) a permutation of \((1,2,3)\). Among zero-defect maximal sources, exactly those with \(\pi=123\), \(-a<h_2<h_1\), or \(\pi=213\), \(-a<h_2\le h_1\), have a positive upward neighbor, with the additional condition \(h_1+h_2<a\) in both cases. For every such source, use **pair \((1,3)\) and shift \(k=\max(0,h_1-h_3)\)**. Its image is upward, belongs to \(M_J\), and has positive defect.

For example, at \(a=b=1\), \(w=(8,-2,0)\) has length \(7\). The complete reflection-shift intervals below \(w\), independently checked by enumerating the 42 subwords’ distinct elements of \([e,w]\) from the reduced word \(s_1s_0s_2s_1s_0s_2s_1\), give:

| Vertex | \(I_{12}\) | \(I_{13}\) | \(I_{23}\) | \(q_w\) |
|---|---|---|---|---:|
| \(x=(2,1,3)\) | \([-1,1]\) | \([-1,0]\) | \([-1,0]\) | \(7-7=0\) |
| \((0,1,5)\), nonmaximal upward neighbor | \([-1,0]\) | \([-2,0]\) | \([-2,0]\) | \(8-7=1\) |
| \((3,1,2)\), maximal upward neighbor | \([-1,1]\) | \([-1,1]\) | \([-1,0]\) | \(8-7=1\) |

For the unbounded check, fixing the residue permutation turns the affine rank inequalities into integer linear bounds on each reflection shift. Summing the interval widths gives the full degree, before any maximality filter. Exact integer-set subtraction in period 3 found no source with a positive upward neighbor but no maximal one of positive defect. In period 4, all \(24\cdot6=144\) source-residue and reflection-pair systems were infeasible even **without** requiring the target to be maximal. By ordinary affine-A lookup (Corollary 1.4), these neighbor tests also rule out a positive defect hidden farther up \([x,w]\).
