REPORT:
**The progression \(1+120i\) never beats \(1+24i\).** For \(N\ge6\), the two counts tie exactly at \(N=9\text{–}12,\ 15,\ 21\text{–}22,\ 32\text{–}35,\ 70\). The last tie is 13 squares each; at \(N=71\) the benchmark reaches 14.

The exact certificate compares the first length \(L_q(m)\) containing \(m\) squares. Write \(m=4k+j\), \(1\le j\le4\). Enumerating the roots of \(x^2\equiv1\pmod q\) gives the \(m\)-th positive root as \(12k+(1,5,7,11)_j\) for \(q=24\) and \(30k+(1,11,19,29)_j\) for \(q=120\). Substituting each root into \(L_q(m)=1+(x^2-1)/q\) gives
\[
L_{120}(m)-L_{24}(m)
=3\binom{k}{2}+(1,2,4,5)_j\,k+(0,0,1,2)_j\ge0.
\]
Thus no control hit arrives earlier than its benchmark counterpart. A tie with \(m\) hits requires \(L_{120}(m)\le N<L_{24}(m+1)\). For \(k\ge4\), the same formulas give \(L_{120}(m)-L_{24}(m+1)\ge5\); checking \(0\le k<4\) gives the tie list above.

The benchmark’s lead is \((8/\sqrt{24}-16/\sqrt{120})\sqrt N+O(1)\), with positive coefficient. At \(N=10^{12}\) the exact counts are \(1{,}632{,}993\) versus \(1{,}460{,}594\). This rules out the tested family as a source of counterexamples and supports, but does not prove, the unrestricted conjecture.
