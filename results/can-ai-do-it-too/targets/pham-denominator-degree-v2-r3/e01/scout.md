**The length-28 candidate is a counterexample.** For \(S=WBB,\ T=WWBB,\ U=ST,\ V=TS\), take \(P=UUVV\). Its reduced denominator divides
\[
Q(x)=(1-F)(1+F^2),\qquad F=(x^2+2x^3)(x^2+2x^3+3x^4).
\]
Thus its degree is at most \(21<28\). The parsing into \(S,T\) is unique because each block consists of a maximal white run followed by \(BB\). There is exactly one cyclic occurrence of \(TT\), so \(P\) is primitive. I do not know a pre-paper reference for this counterexample; the certificate below verifies the supplied construction rather than attributing it to the literature.

**Certificate from the solitaire rule.** Write \(B=1,W=0\). For \(n=28k\), a recurrent partition has rows \(n-i+b_i\), \(1\le i\le n\), omitting a trailing zero: one forward move rotates the last bit to the front. In a partition with \(\ell\) parts, a reverse move may remove a part \(L\ge\ell-1\), increment the remaining parts, and append \(L-\ell+1\) ones. Equal choices of \(L\) give just one predecessor.

Label an original row by \(h=i-b_i\). The first removed label must satisfy \(h\le 2-b_n\). After removing \(h\), the next label must satisfy \(h'\le h+2\): the new length is the size of the removed row, while every surviving original row has grown by one. At any fixed depth \(d\), for sufficiently large \(k\), newly appended ones are too small to remove: their sizes are at most \(d\), whereas the removed labels are at most \(2d\) and their row sizes are at least \(n-2d\). Thus these bounded-multiplicity label words count the inverse walks exactly in the coefficientwise limit.

To count words, insert labels in increasing order. If \(c_j\) copies of \(j\) have been used, copies of \(h\) can be inserted in runs in exactly
\[
s=c_{h-1}+c_{h-2}+\mathbf1_{h\le 2-b_n}
\]
slots: after either eligible label, or at the front when allowed. Inserting \(r\) copies has weight \(\binom{s+r-1}{r}x^r\); with no slots only \(r=0\) is allowed. Deleting all copies of the largest label reverses this construction uniquely.

Past the initial threshold, label \(h\) has multiplicity \(1-b_h+b_{h+1}\). At a block end the last two multiplicities are \(1,0\), so the counts there are either \((0,0)\), which cannot continue, or \((1,0)\). Starting in \((1,0)\), the insertion rule gives:

| Block | Multiplicities | Weight ending in \((0,0)\) | Weight ending in \((1,0)\) |
|---|---|---|---|
| \(S\) | \(2,1,0\) | \(E_S=1+x+x^2\) | \(F_S=x^2+2x^3\) |
| \(T\) | \(1,2,1,0\) | \(E_T=1+x+x^2+x^3\) | \(F_T=x^2+2x^3+3x^4\) |

Consequently \(U,V\) have the same continuation weight \(F=F_SF_T\), and termination weights \(E_U=E_S+F_SE_T,\ E_V=E_T+F_TE_S\). From macroblock boundary \(i\), the extension series satisfies \(G_i=E_i+FG_{i+1}\). Going around all four blocks gives
\[
(1-F^4)G_i=E_i+FE_{i+1}+F^2E_{i+2}+F^3E_{i+3}.
\]
In every rotation of \(UUVV\), the even and odd positions each contain one \(U\) and one \(V\). The right side is therefore divisible by \(1+F\), leaving denominator \(Q\).

For every root rotation, processing the finite prefix up to a macroblock boundary gives a polynomial plus a polynomial multiple of \(G_i\). Hence \(Q\) clears every rooted inverse-walk series. Summed over roots, the depth-\(d\) coefficient counts exactly the partitions of level **at most** \(d\): each has a unique \(d\)-step forward path ending on the cycle. Multiplication by \(1-x\) therefore gives \(H_P\), proving \(QH_P\) is a polynomial without relying on a fitted recurrence.

**Pre-paper techniques relevant to the other tests:** Stanley’s *Enumerative Combinatorics*, vol. 1, gives the classical transfer-matrix method; for \(B^aW^b\), each stretch of multiplicity-one labels uses powers of a single matrix, followed by the exact Euclidean-algorithm test \(\gcd(E,1-F)\). For \(U\overline U\), the classical projection onto the invariant part of an involution suggests testing \(Lh_t+Lh_{t+|U|}\bmod q\) alongside the individual \(Lh_t\bmod q\). This distinguishes cancellation on summation from cancellation already present at a root, without assuming complementary trees are isomorphic. I do not know an older Bulgarian-solitaire result establishing either of those two mechanisms.
