REPORT:

**No counterexample exists in this family.** For every prime \(p>3\) such that \(2p+1\) is prime, \(S=\Phi_{3p}+\Phi_{2p+1}\) is irreducible over \(\mathbb Q\). The direct search found no divisor among 216 nonreciprocal sextics at \(p=173\), or \((n,m)=(519,347)\). The following exact certificate rules out divisors of **every** proper degree, uniformly in \(p\).

The degree gap is \(2\), so by Lemma 3.1 every reciprocal divisor of \(S\) divides \(x^2-1\). Since \(S(1)=2p+2\) and \(S(-1)=2\), there is none of positive degree. In particular, the non-cyclotomic part is \(S\) itself.

Set
\[
F=(1-x^3)S=2+x^2+(1-x)x^p+(1-2x-x^2-x^3)x^{2p}.
\]
If \(S\) split, it would have a proper monic integer factor \(f\) with \(f(0)=1\): the constants multiply to \(2\) and are positive because \(S\) has no real roots. Write \(\widetilde f\) for coefficient reversal. Then \(W=(F/f)\widetilde f\) would differ from \(F\), since \(f\) is nonreciprocal, but would have the same endpoints and satisfy \(W\widetilde W=F\widetilde F\).

**Exact uniqueness certificate.** Put \(N=2p+3\), \(l_i=[x^i]W\), and \(r_i=[x^{N-i}]W\). The coefficient of \(x^N\) in \(W\widetilde W\) fixes the squared coefficient norm at \(14\). The endpoints \((l_0,r_0)=(2,-1)\) spend \(5\). At each depth \(i\), enumerate integer pairs \((a,b)=(l_i,r_i)\) within the remaining norm budget, requiring
\[
-a+2b+\sum_{j=1}^{i-1}l_jr_{i-j}=[x^i](F\widetilde F).
\]
At depths \(1,2,3\) the targets are \(-2,-5,1\), and the numbers of surviving prefixes are respectively \(3,2,1\). The unique survivor is
\[
(l_0,\ldots,l_3)=(2,0,1,0),\qquad
(r_0,\ldots,r_3)=(-1,-1,-2,1),
\]
with norm budget \(2\).

These prefixes match \(F\). At each depth \(4\le i<p\), the next pair of \(F\) is zero, so the recurrence requires \(a=2b\); the budget forces \(a=b=0\). Only depths \(p,p+1\) remain. Writing their pairs as \((a,b),(c,d)\), the two coefficient equations and remaining norm are
\[
-a+2b=-1,\qquad -a-c+2d=0,\qquad a^2+b^2+c^2+d^2=2.
\]
Their only integer solution is \((1,0,-1,0)\), again matching \(F\). Thus \(W=F\), contradicting the proposed split. This closes the gap-two family, not Nicol’s conjecture in general.
