REPORT:

**The hypothesis holds at \(n=8282\): \(\Delta(8282)\le 3\).** Of the 12 allowed boundary seeds, 10 have no extension with four zero moments. The other two extend only to the all-zero and all-one profiles, respectively. There is no counterexample at this dimension.

The exact seed enumeration gave \(A_i=A_0\mathbin{\oplus}(ih\bmod 2)\), \(F(8273+i)=A_i+b\), and a constant bit \(c\) on \([4138,4144]\). All 12 labels survived the rows at \(8269,8263,4133,4129,4127,8243,8237\), each with a unique assignment on the indices examined.

For reproducibility, the subsequent joins used primes \(2900<p<8237\) with \(p<4127\) or \(p>4140\). Writing \(8279=sp+r\), each join imposed \(D_1^rD_p^sF(u)\equiv0\pmod p\) for \(u=0,1,2,3\). I chose the prime introducing the fewest unassigned indices, breaking ties toward the larger prime, and retained every labeled binary match. At \(3989\to7963\) the counts were \(994\to12\); at \(3889\to7759\to7757\) they were \(15604\to24\to12\). Before prime \(6917\), each seed again had exactly one assignment on
\[
[0,1335]\ \cup\ [3491,4791]\ \cup\ [6947,8282].
\]
Crucially, **every assignment was constant on \([3491,4791]\)**. No further prime rows were needed.

Complement that central bit to zero. If any occupied layer remains, let \(t\le3490\) be the largest occupied folded index and reflect so \(F(t)=1\). Set \(a=8282-2t\) and use the cubic \(P(x)=(x+a)(x^2-(a+8)^2)\) at \(x=8282-2k\). It kills the reflected leading bit because \(P(-a)=0\), while \(P(a)<0\).

With \([z]_+=\max(z,0)\), an upper bound on all opposition to the leading term, relative to its magnitude, is
\[
U(t)=\sum_{j=1}^{t}
\frac{\binom{8282}{t-j}}{\binom{8282}{t}|P(a)|}
\sum_{\epsilon=\pm1}[(-1)^jP(\epsilon(a+2j))]_+ .
\]
This allows the two reflected bits to be chosen independently. The signs depend only on \(j\); the normalized polynomial magnitudes are \(\tfrac{|j-4|}{4}(1+\tfrac j{a+4})\) times \(1+j/a\) or \(j/a\). These and the binomial ratio are nondecreasing in \(t\). At the worst endpoint, exact integer arithmetic gave
\[
\left\lfloor10^{12}U(3490)\right\rfloor=980066425618,
\]
so the opposition is strictly smaller than the leading term. The cubic pairing therefore cannot vanish, whereas \(M_0=M_1=M_2=M_3=0\) would make every cubic pairing zero. This excludes every nonconstant extension at \(8282\), not at arbitrary \(n\).
