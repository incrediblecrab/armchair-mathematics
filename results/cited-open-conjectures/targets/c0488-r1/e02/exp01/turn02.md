REPORT:

**No counterexample.** The box bound is sharp for every \(d,m,r\), and the exact maximum in the calibration \((d,m,r)=(3,4,9)\) is **45**. The remaining gap is algebraic: the box proof applies to arbitrary geometric base loci if EGH holds for the corresponding regular sequence.

**Exact computation.** In \(\{0,1,2\}^4\), there are 31 exponents of degree at most three. I enumerated all \(\binom{31}{5}=169{,}911\) choices of five omissions and counted the box exponents coordinatewise above at least one omission. The minimum was **36**, attained by 18 choices, leaving at most \(81-36=45\) standard monomials. The fifth lex-largest low exponent is \(a=(1,2,0,0)\), so \(\omega'_6=(1,2,0,0,0)\) and \(H'_6=27+2\cdot9=45\). Keeping exactly the exponents lex-smaller than \(a\) attains 45, with counts by degree \((1,4,9,12,11,6,2)\). An independent nested-slice computation found equality at all 110 tested parameter triples: every admissible \(r\) for \((d,m)=(1,4),(5,1),(5,2),(2,5),(4,3),(3,4)\).

**Why the box bound holds in general.** Write \(B=\{0,\ldots,d-1\}^m\), \(U=\{b\in B:|b|\le d\}\), and \(k=r-m\). The first element of \(\Omega'\) is \((d,0,\ldots,0)\); the remaining elements are exactly \((b,d-|b|)\) for \(b\in U\), in descending lex order. Thus \(k=0\) gives the full box of size \(d^m=H'_1\). For \(k>0\), let \(a\) be the \(k\)-th largest element of \(U\); its paper index is \(k+1=r-(m-1)\).

Take any \(k\) omitted exponents \(b\in U\) and homogenize them to \(x^bz^{d-|b|}\). Work modulo \((x_1^d,\ldots,x_m^d,z^{T+1})\), where \(T=d+m(d-1)\). Degree-\(T\) monomials correspond bijectively to \(c\in B\) by \(c\mapsto x^cz^{T-|c|}\). Since \(T-|c|\ge d\), such a monomial is a multiple of a chosen monomial exactly when \(c\ge b\) coordinatewise. Its exponent must therefore also be omitted.

By the **Clements–Lindström shadow theorem**, the \(k\) lex-largest degree-\(d\) monomials minimize the number of degree-\(T\) multiples, and their multiples form a lex segment. This segment contains the monomial indexed by \(a\), and contains none indexed lex-below \(a\), since taking a multiple cannot decrease any coordinate. Hence every admissible order ideal has size at most
\[
\#\{c\in B:c<_{\rm lex}a\}
=\sum_{i=1}^m a_i d^{m-i}
=H'_{r-(m-1)}(d,m).
\]
The displayed lex-smaller set is itself an order ideal omitting exactly \(k\) elements of \(U\), proving sharpness.

**EGH status.** For the reduced base set \(X\), choose the linear form to miss the *whole* containing complete intersection. The Artinian reduction then has length \(|X|\), its defining ideal contains a degree-\((d,\ldots,d)\) regular sequence, and its cumulative Hilbert function through \(d\) is at most \(\binom{m+d}{d}-r\). EGH would give a box order ideal with that Hilbert function, omitting at least \(r-m\) low exponents because \(|U|=\binom{m+d}{d}-m\). No proved EGH case identified here covers **four arbitrary cubics**: the fast-growth degree criterion fails (\(3<2+2+2\)), and the split-form results require an extra hypothesis. Thus **45 is an unconditional box maximum, but the geometric upper bound \(u_9(3,4)\le45\) remains conditional by this route**.
