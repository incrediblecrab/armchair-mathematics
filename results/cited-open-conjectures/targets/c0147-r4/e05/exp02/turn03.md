REPORT:

**None of the eight proposed targets is a counterexample, in any degree.** Exact computation found 2,034 positive coefficients and no negative ones. Each Schur coefficient polynomial is strictly positive on the interval shown and zero outside it. This rules out the two-boundary hypothesis for these targets, not Haglund’s conjecture in general.

The target is indexed by \(\lambda'\); the polynomial tested is \([s_\lambda]J_\mu(x;q,q^k)/(1-q)^{|\mu|}\). The shapes are \(\mu=(8,5,4,3,2,1)\) for \(k=3\) and \(\mu=(10,6,5,4,3,2,1)\) for \(k=4\).

| \(k\) | \(\lambda'\) | Exact positive support | First three coefficients on support | Minimum on support |
|---:|:---|:---|:---|---:|
| 3 | \((14,6,3)\) | \(15\)–\(184\) | \(1,26,341\) | 1 |
| 3 | \((14,5,4)\) | \(15\)–\(184\) | \(2,48,589\) | 2 |
| 3 | \((13,7,3)\) | \(14\)–\(185\) | \(3,74,932\) | 3 |
| 3 | \((13,6,4)\) | \(13\)–\(186\) | \(1,29,414\) | 1 |
| 4 | \((21,7,3)\) | \(32\)–\(365\) | \(2,66,1112\) | 2 |
| 4 | \((21,6,4)\) | \(31\)–\(366\) | \(1,35,621\) | 1 |
| 4 | \((20,8,3)\) | \(30\)–\(367\) | \(5,163,2724\) | 5 |
| 4 | \((20,7,4)\) | \(29\)–\(368\) | \(4,134,2298\) | 4 |

For every target, the minimum over degrees \(0\) through \(80\) is zero; the minimum **from onset through degree 80** is the last column. All eight polynomials rise strictly from onset to the middle pair of equal coefficients and are palindromic.

**Why the computation covers every degree:** I used backward horizontal-strip branching and principal specialization on \(A_k\), then applied the signed three-variable alternant and the integral-form normalization before checking signs. Equation (2.5) bounds the numerator degree by
\[
L=\sum_{c\in\mu}\bigl(\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)\bigr),
\]
giving \(L=222\) and \(428\), respectively. I computed the quotient series through degree \(L\) with exact integers. In each case its last \(n=|\mu|\) coefficients, in degrees \(L-n+1,\ldots,L\), were zero. Thus multiplying its degree-\((L-n)\) truncation by \((1-q)^n\) recovers the numerator through degree \(L\); since both sides have degree at most \(L\), they agree identically.
