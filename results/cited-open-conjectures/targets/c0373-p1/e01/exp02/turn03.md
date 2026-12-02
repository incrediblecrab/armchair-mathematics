REPORT:

**No counterexample in the prescribed windows.** All **1,128** integer entries \((L^sP_n)_k\) tested on the six core windows were strictly positive for \(1\le s\le6\). At every depth in every row, the weakest inequality occurred at the **rightmost core site**. Shifting the mesh did not reveal a weaker interior site.

For a neighboring triple \(A,B,C\) at depth \(s-1\), failure at depth \(s\) requires \(AC/B^2>1\). Each depth column below is the exact integer \(\lfloor 10^9\max_{k\text{ in core}} AC/B^2\rfloor\); only the scaled location \(t\) is rounded.

| \(n\) | Core \(k\) | \(t\) at weakest site | \(s=1\) | \(s=2\) | \(s=3\) | \(s=4\) | \(s=5\) | \(s=6\) |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| 256 | 20–47 | 5.754329 | 941679391 | 888148180 | 789913010 | 624731630 | 390672075 | 152714239 |
| 264 | 21–48 | 5.923821 | 943068770 | 890699967 | 794404445 | 631820644 | 399572795 | 159749737 |
| 576 | 35–65 | 5.720231 | 955683360 | 914413171 | 837047639 | 701324227 | 492253722 | 242449212 |
| 588 | 35–66 | 5.874243 | 956521471 | 915969795 | 839861694 | 706020147 | 498852862 | 248989267 |
| 961 | 47–81 | 5.889130 | 963052804 | 928355179 | 862591923 | 744654062 | 554889363 | 308058908 |
| 976 | 48–81 | 5.720909 | 962745952 | 927796477 | 861580674 | 742929369 | 552334493 | 305233380 |

I reconstructed the cumulative permutation counts \(U_k(n)\) using Bornemann’s recurrence (35), with integer arithmetic for the first pair and Chinese remaindering to a modulus exceeding \(n!\) for the other pairs. I then formed \(P_{n,k}=U_k(n)-U_{k-1}(n)\), included six actual neighbors on each side, and dropped one site from each end at every iteration.

The closest approach to failure was \((n,k,s)=(961,81,1)\), where \(0.963052804\le AC/B^2<0.963052805\). In every row the maximum ratio **decreased** with depth. The narrow-window hypothesis is therefore unpromising on these meshes through depth six; the result is consistent with Conjecture 1.2, not a proof of it.
