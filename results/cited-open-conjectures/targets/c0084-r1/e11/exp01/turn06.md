REPORT:

**No counterexample to §1.2 was found.** The five-leaf split does show why the statement needs noncover reflections: one zero-defect start has a positive witness, but its **only** positive maximal reflection neighbor is three ranks higher.

I tested every proper one-leaf split of every affine \(D_4\) minimal top through length 24, up to permutation of the five leaves. Across 19,794 top orbits and 306,414,343 comparable maximal starts, 137,286 starts had zero defect and a positive witness above them. Of these, 137,285 had a positive maximal cover. The remaining start is certified below.

For the 144 prioritized old pairs, allowing all reduced expressions and transporting starts to the chosen top representatives gave 732 distinct comparable split starts: 700 became positive, 20 had zero defect throughout their upper interval, and the remaining 12 each had **two** positive maximal covers. At the proposed first top `2102452102432102·01345`, the start `423102·01345` already has degree 22 against top length 21; `425102·01345` is not below the top.

**Exact noncover certificate.** Let \(r=01345\), with words in product order. Take
\[
w=252342152342152342152032\,r,\qquad
x=32452132052\,r,\qquad
z=3242352132052\,r.
\]
These are maximal representatives with \(x<z<w\), of lengths \(16,18,29\) respectively in that order. The top is a proper split: interchanging labels 4 and 5 in its prefix and then folding 5 into 0 recovers the old minimal word `242302142302142302142032`.

The unrestricted degrees are \(d_w(x)=16+13=29\) and \(d_w(z)=30\). Here is the **complete** list of upward maximal reflection neighbors \(s_\beta x\), grouped by length and degree. Left roots are in simple-root order \(0,1,2,3,4,5\).

| \(\ell(s_\beta x)\) | Left roots \(\beta\) | \(d_w(s_\beta x)\) |
|---:|---|---:|
| 17 | \((0,0,0,0,0,1),\ (0,0,1,0,0,0),\ (0,1,1,1,0,0)\) | 29 |
| 19 | \((0,0,1,0,0,1)\) | 29 |
| **19** | **\((0,1,1,1,0,1)\)** | **30** |
| 21 | \((0,1,2,1,0,1),\ (0,1,2,1,1,0)\) | 29 |
| 23 | \((0,1,3,1,1,1)\) | 29 |

I checked this certificate directly in the full group. For each position \(i\) of the displayed reduced word for \(w\), I applied every subword of its preceding prefix to the simple root at \(i\), obtaining 1,785 distinct candidate roots after sign normalization. This includes every edge label below \(w\) by the subword and deletion properties. I tested each reflected endpoint for Bruhat membership and counted it **before** filtering for maximality.

Thus the split hypothesis fails on all 144 targeted pairs. The broader search produced a genuine obstruction to checking only covers, but the unique noncover detector preserves §1.2. This is evidence for the stated assertion, not a proof.
