REPORT:

**No counterexample. The \(R(q)=512\) tier is excluded at \(N=57\), without a bound on \(q\).** In fact,
\[
\max_{a,\,q\ne0:\,R(|q|)\le512} Q(57;q,a)=12.
\]
The benchmark \(a=1,q=24\) attains 12 at indices \(0,1,2,5,7,12,15,22,26,35,40,51\). Any win at 57 now requires a primitive step with \(R(q)\ge1024\).

**Why the pair test covers the tier.** Take a positive primitive step and write \(e=v_2(q)\). For \(e\ge3\), there are at most seven odd prime-power factors. Split them three and four between \(D_1,D_2\), assigning \(2^{e-1}\) and \(2\) respectively, so \(D_1D_2=q\). Modulo \(2^{e-1}\), every root is \(\pm x_1\): of \(x-x_1,x+x_1\), one has 2-adic valuation one and their product is divisible by \(2^e\). Thus each divisor sees at most 16 root residues. For \(e=2\), split at most eight odd factors four and four, assigning \(2\) to each divisor; the same bound holds. The larger divisor \(D\) has \(D^2/q\ge1\) and at most eight classes **up to sign** (just one if \(D=2\)). Thirteen roots therefore force two disjoint pairs. No bound on \(R(D)\) itself is needed.

For either pair, a root sum or difference is \(kD\). If the root diameter \(L\ge D/2\), then \(L\le\sqrt{56q}\) and
\[
2x_{\max}\le L+56q/L\le D/2+112q/D,
\]
so the integer coefficients \(k,l\) are at most 112. If \(L<D/2\), neither difference can be a multiple of \(D\), and the two sums must be the same multiple \(S\) of \(D\). This is covered by \(k=l=1,\ r=S^2/q\ge1\).

**Exact enumeration.** Solving the stated \(F\)-equation over all 83,160 disjoint index placements gave 21,774 positive-anchor models and **300,508 containing windows**, reproducing the logged count. Zero anchors added 539 windows. After square-scale deduplication, 276,549 windows remained. None had 13 hits; exactly seven had 12, all shifts of \(1+24i\) with initial terms \(-119,-95,-71,-47,-23,1,25\).

The remaining parity cases do not need the pair test. An odd step visits distinct residues modulo 64, only 12 of which are squares. For \(e=1\), primitive hits occupy one index class modulo 4, hence at most 15 slots; 13 hits would force four consecutive occupied slots, contradicting Fermat’s four-squares theorem. The paper’s primitive reduction only shortens the window and replaces the step by a divisor, so it cannot increase \(R\). This closes the proposed tier, not the unrestricted conjecture.
