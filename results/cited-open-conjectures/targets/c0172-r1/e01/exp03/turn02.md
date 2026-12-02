REPORT:

**No counterexample occurs in the specified collar family on at most 18 vertices.** All 284 cases up to cap symmetry had \(T>0\), and a coloring was checked directly against every open neighborhood in each case. This rules out the hypothesis in the tested range, not for larger collars or near-triangulations generally.

| Inner cycle | Cap face centers | Cases | Exact range of \(T\) |
|---|---|---:|---:|
| Square | None | 36 | 1,590–166,116 |
| Square | All | 36 | 10,698–488,976 |
| Pentagon | None | 131 | 12,780–1,651,134 |
| Pentagon | All | 81 | 242,808–3,631,800 |

For each case, I enumerated the binary assignments \(S\) fixed to zero at \(a_0\) and nonconstant on every open neighborhood. Integer XOR convolution counted the ordered pairs \(x,y\in S\) with \(x\oplus y\in S\). This is exactly the number \(T\) of valid four-colorings fixed to color zero at \(a_0\), without imposing properness. Direct four-color enumeration independently gave the smallest count, **1,590**, for the uncentered square with no arc extras.

The **lowest compatibility fraction** occurred for the square with diagonal \(a_0a_2\), both cap faces centered, and two extras on every arc. Here \(|S|=6,303\) and \(T=488,976\): only \(488,976/6,303^2\approx1.23\%\) of binary pairs worked, but the set was not sum-free. One witness colors \(a_0,\ldots,a_3\) as \((0,3,1,3)\), \(t_0,\ldots,t_3\) as \((1,2,2,1)\), both extras on the \(t_3\)-to-\(t_0\) arc as \(2\), and all remaining extras and both centers as \(0\).
