REPORT:
**All three proposed seeds are excluded, but neither `answer_P` nor `answer_notP` is proved.** The strongest result from this line is that every Boolean function of degree at most three, in any dimension, has singleton sum at most \(3/2\). This is sharp: three-bit majority is \((x_1+x_2+x_3-x_1x_2x_3)/2\). The all-dimensional cubic bound is an informal proof; the finite-dimensional Lean results are distinguished below.

**Lean status.** The exact reusable Lean text is the Turn 5 block from `open Polynomial` through the final `linarith` of `cubic_eight_bound`, inclusive. Every declaration in that prefix was accepted, with only style warnings. Its public results are:

| Lean theorem | Hypotheses on Boolean \(f\) | Conclusion |
|---|---|---|
| `quintic_eleven_bound` | \(n=11,\ \deg f\le5\) | `singletonSum f ≤ 17/8` |
| `septic_thirteen_bound` | \(n=13,\ \deg f\le7\) | `singletonSum f ≤ 247/96` |
| `cubic_nine_bound` | \(n=9,\ \deg f\le3\) | `singletonSum f ≤ 9/5` |
| `cubic_eight_bound` | \(n=8,\ \deg f\le3\) | `singletonSum f ≤ 9/5` |

The only error in Turn 5 was at `Submitted.lean:304:34`, on the final `rcases … <;> linarith` of `cubic_seven_strict`: maximum recursion depth was reached. That theorem is **not** counted as Lean-proved.

**Exact layer certificates.** Let \(W=\sum_i x_i\), \(g(w)=\mathbb E[f\mid W=w]\), and \(q(w)=(g(w)-g(-w))/2\). On a layer with \(k=(n-w)/2\) negative signs, a monomial of size \(r\) in the indicators \(y_i=(1-x_i)/2\) has mean \(\binom{k}{r}/\binom nr\). Thus \(g\) agrees on the layers with a polynomial of degree at most \(\deg f\), and \(q\) is odd of at most that degree. Also \(|q|\le1\) on the layers. By symmetry of \(W\),
\[
\operatorname{singletonSum}(f)=\mathbb E[Wf]=\mathbb E[Wq(W)].
\]

The following identities were checked in exact rational arithmetic. The last column gives \(\mathbb E[W^2],\mathbb E[W^4],\ldots,\mathbb E[W^{d+1}]\), computed as \(2^{-n}\sum_k\binom nk(n-2k)^{2j}\). Substituting \(q(w)=w,w^3,\ldots,w^d\) on the right gives those same entries, proving each identity by linearity.

| \((n,d)\) | \(\mathbb E[Wq(W)]\) | Even moments |
|---|---|---|
| \((7,3)\) | \(7(q(3)+q(5))/8\) | \(7,133\) |
| \((8,3)\) | \((7q(4)+2q(6))/5\) | \(8,176\) |
| \((9,3)\) | \(9q(5)/5\) | \(9,225\) |
| \((11,5)\) | \((33q(5)+q(11))/16\) | \(11,341,16511\) |
| \((13,7)\) | \(13(66q(3)+165q(5)+32q(9)+3q(11))/1344\) | \(13,481,28093,2172001\) |

All weights are positive. Their sums in the last two rows are \(17/8<\sqrt5\) and \(247/96<\sqrt7\), excluding the specified quintic and septic seeds.

**Why seven bits give a strict cubic bound.** The first row gives at most \(7/4\). Equality would require \(q(3)=q(5)=1\). Since \(|g|\le1\), this forces \(g(3)=g(5)=1\) and \(g(-3)=g(-5)=-1\). The even part of \(g\) has the form \(a+bw^2\); it vanishes at both \(3\) and \(5\), so it is identically zero. Hence \(g=q\). But every odd cubic satisfies
\[
q(7)=\tfrac72\bigl(q(5)-q(3)\bigr),
\]
as is checked on \(w\) and \(w^3\). Thus \(g(7)=0\), impossible: the \(W=7\) layer consists of one point, where \(f\) is Boolean. This rules out equality without any assumption of balance.

**Reduction from arbitrary dimension.** For a Boolean cubic, write \(f=1-2p(y)\), where \(p\) is \(0,1\)-valued and multilinear of degree at most three. Its monomial coefficients are integers by inclusion–exclusion on the \(0,1\) cube. Substituting \(y_i=(1-x_i)/2\), each nonconstant coefficient of \(f\) is therefore a multiple of \(1/4\): a monomial of size \(r\le3\) contributes an integer multiple of \(2/2^r\).

Reflect coordinates to make all singleton coefficients nonnegative. If one is zero, restrict that coordinate to the better of its two slices. The old singleton sum is the average of the two slice sums, since each surviving coefficient is the average of its restrictions and the dropped coefficient was zero. Reflect again if needed. These steps never decrease the sum or increase the degree, and every restriction removes a coordinate. At termination either no coordinates remain, or all \(m\) remaining singleton coefficients are at least \(1/4\). Consequently
\[
m/4\le\operatorname{singletonSum}(f_{\rm reduced})\le\mathbb E|W_m|.
\]
For \(m>0\), telescoping the positive half of the binomial sum using
\((m-2k)\binom mk=m(\binom{m-1}k-\binom{m-1}{k-1})\) gives
\[
\frac{\mathbb E|W_m|}{m}=\binom{2t}{t}/4^t,\qquad t=\lfloor m/2\rfloor.
\]
This decreases with \(t\), by the factor \((2t+1)/(2t+2)\), and is already \(63/256<1/4\) at \(m=10\). So \(m\le9\). The eight- and nine-bit certificates give \(9/5<m/4\) in both cases, leaving \(m\le7\). Pad with dummy coordinates to seven bits. The strict bound just proved puts the reduced sum below \(7/4\); as a multiple of \(1/4\), it is at most \(3/2\). The original sum was no larger.

These obstructions retire the three searches. They do not control singleton sums as the degree grows, which is what remains necessary to settle \(P\).
