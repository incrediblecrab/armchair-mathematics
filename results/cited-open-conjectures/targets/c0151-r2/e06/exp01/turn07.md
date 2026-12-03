REPORT:

The fixed \(r=4\) witness is false even on graphs that survive the density, block, and core-label screens. Optimizing its scale \(t\) alone does not repair it. Degree centering (\(\theta=1\)) does repair the entire family below. **No counterexample to (3) was found.**

Take the 36 two-element subsets of \(\{0,\ldots,8\}\). Replace each by an independent bag and join two bags completely exactly when their subsets are disjoint. Give the five edges of the cycle \(0,1,2,3,4,0\) bag size \(8k\), give \(\{5,6\}\) and \(\{7,8\}\) size \(9k\), and give every other bag size 1. Then \(n=58k+29\) and \(\omega=4\): a clique is a matching on nine points. The template is \(KG(9,2)\), so \(\chi=7\). Its nine cycle edges induce \(\overline{C_9}\), ruling out both clique-budget splits: a proper subset of \(j\) cycle edges contains a matching of size at least \(\lceil j/2\rceil\).

Exact polynomial sign checks gave these thresholds for positive integer \(k\):

| Test | Exact result |
|---|---|
| Passes the \(\chi=7\) density threshold \(\delta>21/32\) | \(k\ge10\) |
| Fixed witness fails | \(k\ge16\) |
| Fixed centering fails for **every** \(t\ge0\) | \(k\ge22\) |
| Degree centering succeeds at \(t=1\) | Every \(k\ge1\) |

At **\(k=22\)**, \(n=1305\), \(m=563711\), and every four-labeling has \(h-5f\le-391845/8\), even if it splits bags. Indeed, the seven heavy bags induce a blow-up of \(C_5\) joined to \(K_2\) at the template level. Choosing one random representative per bag forces a monochromatic edge, giving \(f\ge176^2\). The best fixed-center slack is strictly negative:
\[
\max_{t\ge0}\left[\frac{9n^2}{16}-\|A+tH_0^\top H_0\|_F^2\right]
=-\frac{4817756901847372199785192307761}{10139248537630783982879387248}.
\]
Yet exact root isolation of \(A_{\rm type}\operatorname{diag}(w)\), with the other 1269 eigenvalues zero, gives **\(151784<9n^2/16-s^+<151785\)**. Thus this is a witness obstruction, not a spectral counterexample.

The adaptive repair extends beyond that ray. Allow arbitrary positive bag sizes \(a\) on the cycle, \(b\) on the matching, and \(c\) elsewhere. At \(\theta=t=1\), exact coefficient comparison gives
\[
\frac9{16}-\frac{\|A+H_1^\top H_1\|_F^2}{n^2}
\;\ge\;\frac{12917}{3438288}>0.
\]
The computation covered all six orderings of \(a,b,c\), using homogeneity to set the smallest size to 1 and expanding in the two nonnegative successive gaps. Since \(s^+\le\|A+H_1^\top H_1\|_F^2\), this certifies (3) strictly on the whole three-parameter family. Degree centering remains promising; the computation does not establish it for general graphs.
