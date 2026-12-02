REPORT:

**No counterexample exists in the proposed three-radius family for odd \(n>8192\).** An exact search ruled out every odd \(a<2^{22}\), and a prime-divisor argument rules out every larger \(a\). This settles the hypothesis, not the general conjecture.

**Exact search.** Deficit at least four requires both \(A_a-A_b+A_c=0\) and \(a^2A_a-b^2A_b+c^2A_c=0\). Using \(A_b/A_a=b(n-a)/(a(n+b))\), these force \(n>ab\), the stated divisor parametrization, and
\[
(c^2-b^2)A_c=(b^2-a^2)A_a.
\]
For \(1\le a\le4{,}194{,}303\), the search examined **6,153,777,916** divisors after the power-of-two filter. Exactly **2,469,169** gave admissible tuples; **none** satisfied the identity. Comparing prime valuations and then stripped units modulo the prime gave the following first obstructions:

| Prime | Tuples rejected |
|---:|---:|
| 2 | 2,340,984 |
| 3 | 119,594 |
| 5 | 8,245 |
| 7 | 328 |
| 11 | 18 |

For example, the first admissible tuple was \((a,b,c,n)=(19,21,35,13699)\). The exact left-to-right ratio in the identity was \(10647321292193842874369/608687524949338973402\), with 2-adic valuation \(-1\), not zero.

**Why the search covers the unbounded tail.** Suppose a solution had \(a\ge2^{22}\). Put \(t=(c-a)/2\), \(h=(n-a)/2\), and \(v=(n+a)/2\). The required identity gives
\[
R=\prod_{i=0}^{t-1}\frac{h-i}{v+i+1}
=\frac{a(b^2-a^2)}{c(c^2-b^2)}\ge n^{-3}.
\]
Each product factor is \(1-(a+2i+1)/(v+i+1)\), with \(v+i+1\le n\). Hence \(R\le e^{-t^2/n}\), so **\(t^2\le3n\log n\)**.

Every prime dividing the denominator block \(v+1,\ldots,v+t\) must be at most \(c\). Indeed, a prime \(p>c\) cannot divide any numerator entry: every difference between a denominator entry and a numerator entry is between \(1\) and \(c-1\). Nor can \(p\) divide \(c(c-b)(c+b)\), since \(c+b\) is even and \((c+b)/2<c\).

For each prime in the block, remove one entry attaining its maximum valuation. The product of the remaining entries divides \((t-1)!\): for each prime \(p\), the \(p\)-part of each remaining entry divides its distance from the chosen \(p\)-maximum, and the product of those distances divides \((t-1)!\). At most \(\pi(c)\) entries were removed, so
\[
(n/2)^{t-\pi(c)}\le(t-1)!<t^t.
\]

Here \(\pi(c)\le c/10\). An exact sieve gave \(\max(10\pi(x)-x)=-541042\) on \(2^{21}\le x<2^{22}\). The bound extends by induction: for larger integer \(x\), all but at most one prime in \((\lfloor x/2\rfloor,x]\) divide \(\binom{x}{\lfloor x/2\rfloor}\le2^x\), giving \(\pi(x)\le\pi(\lfloor x/2\rfloor)+1+x/21\le x/10\).

Now \(D>0\) gives \(c^2>3(a+1)^2+1\), hence \(t>c/5\). Thus \(\pi(c)<t/2\), and the factorial inequality gives \(t>\sqrt{n/2}>a/2\). Consequently \(c=a+2t<4t\), sharpening the bound to \(\pi(c)<2t/5\). Applying the same inequality again gives **\(t^2>(n/2)^{6/5}\)**.

This contradicts \(t^2\le3n\log n\) for \(n>ab\ge2^{44}\): at \(n=2^{44}\), \(3\log n<132\) and \(132^5<2^{38}\), and \(n^{1/5}/\log n\) increases thereafter.
