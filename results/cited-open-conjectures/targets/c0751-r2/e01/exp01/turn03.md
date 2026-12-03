REPORT:
**No counterexample exists with any of the prescribed projection pairs tested.** The exact search allowed multiple spatial points to hit the same projection point. Nevertheless, for every identical pair \(A=B\), the only line-all-even support was the diagonal lift \(D_A=\{(x,x,t):(x,t)\in A\}\). For the two mixed pairs, no support was line-all-even.

| Prescribed projections | Supports hitting both projections | Even-sized supports | Line-all-even supports | Survivor’s line counts \(n_S(d):\#d\) over secant directions |
|---|---:|---:|---:|---|
| \(S_8,S_8\) | 12,985 | 6,493 | 1 | 4:1, 6:11 |
| \(S_8,S_{10}\) or reverse (each) | 787,969 | 393,985 | 0 | — |
| \(S_{10},S_{10}\) | 1,224,898,129 | 612,449,065 | 1 | 4:1, 6:2, 8:11 |
| \(S_{14},S_{14}\) | 168,610,225 | 84,305,113 | 1 | 6:2, 8:2, 10:4, 12:20 |
| \(S_{16},S_{16}\) | 168,610,225 | 84,305,113 | 1 | 8:3, 10:3, 12:2, 14:28 |
| \(S_{18},S_{18}\) | 8,261,901,025 | 4,130,950,513 | 1 | 8:2, 10:2, 12:4, 14:4, 16:28 |
| Paley \(p=47\), identical pair | 117,649 | 58,825 | 1 | 18:46 |

Every survivor has the same exact odd-plane witness: \(p\cdot(1,-1,0)=0\) for every \(p\in D_A\), so **\(m_{D_A}(1,-1,0)=1\)**. Every pair of distinct secant directions gives this same projective normal; the respective pair multiplicities are \(66,91,378,630,780,1035\) in survivor-row order.

The integer cases were exhausted by SAT using parity constraints on occupied line classes. The Paley case also has a direct obstruction: the singleton fibre forces \((2,2)\) in vertex-index notation, and its secant to **each** of the 12 possible off-diagonal points is uniquely determined in the entire 36-point ambient set, as verified by exact cyclotomic arithmetic. Thus any even-sized support containing an off-diagonal point has an odd plane count of \(|S|-1\) for a generic normal perpendicular to that secant.

These instances are exhausted, not merely unpromising. They support a positive answer to Question 1.1 but do not settle it for other projections.
