REPORT:

No counterexample. The proposed shape inequalities hold for every \(s,i\), and the first can be sharpened to \((j+1)b\le(i-1)^2a\). Together they prove
\[
[x^d](P_{m-1}P_{n+1}-P_mP_n)\ge0
\quad\text{for }m\ge2,\quad n\ge\max(m,2m-3),\quad d\ge m+1.
\]
The cutoff \(2m-3\) is sharp for requiring every individual insertion contribution to be nonnegative, **not** for the conjecture.

**Exact computation.** Young-lattice branching checked 376,325 shapes through size 43, including 63,260 with tied first rows. None of the proposed inequalities failed in 903 width triples. Among 284,736 endpoint pairs tested near the cutoff, none failed at or above it; 1,680 had a negative endpoint one below it. For \(m=12,\ldots,19\), the exact endpoint cutoffs covering all degrees \(12\le d\le m\) were respectively \(21,23,28,41,61,94,146,229\). Combined with the supplied checks through \(n=260\) and for \(d\le11\), this rules out **every \(m\le19\)**. All 230 tested cases at \(n=261\) where an endpoint was negative had strictly positive full coefficient \(D\).

**Why the shape bound holds.** For a shape \((i,\mu)\) of size \(s+1\), let \(T_\mu,L_\mu\) count tableaux whose maximum is in the first row or below it. Fix the relative tableau order below the first row. After the compulsory top-left cell, encode the tableau by a word with \(i-1\) first-row letters and \(j+1\) lower letters. If the word ends in a first-row letter, exchange it with any marked lower letter. This preserves validity: first-row cells only move earlier and lower cells only move later. Marking the exchanged position makes the operation reversible on its image. Hence
\[
(j+1)T_\mu\le(i-1)L_\mu.
\]
Tied first rows cause no exception: \(T_\mu=0\).

Now \(\|T\|^2=b\), \(\|T+L\|^2=c\), and \(L\) is the projected Young-lattice up operator applied to the width-\(i\) dimension vector of squared norm \(a\). The rank-\(j\) up operator has norm \(\sqrt{j+1}\), so \(\|L\|^2\le(j+1)a\). Taking norms gives the sharpened first inequality; the triangle inequality gives \(c\le(\sqrt{(j+1)a}+\sqrt b)^2\). Consequently \(c-b\le(s+i-1)a\).

**Why both endpoints pass.** At \(u=1\), \(F\ge(n-s-i+1)a\ge0\) for \(n\ge2s-1\). At the other endpoint,
\[
F\ge(\ell-j-1)a+(n-\ell)b-2\sqrt{(j+1)ab}.
\]
For \(d\ge m+1\), \(\ell\ge j+2\). If \(\ell<n\) and \(i\ge2\), the two integer factors \(\ell-j-1\) and \(n-\ell\) are positive, so their product is at least their sum minus one, \(n-j-2\ge j+1\). AM–GM applies. For \(i=1\), \(b=0\); for \(\ell=n\), the endpoints coincide; and for \(i=m\), \(F=u-1\). Affinity covers every intervening slot count.

**Sharpness certificate.** Take any \(s\ge3\), \(m=s+1\), \(n=2s-2\), \(d=m+n-1\), and the increasing long-side permutation. Then \(\ell=n,\ i=s,\ u=1\), and \((a,b,c)=(1,(s-1)^2,s^2)\), giving \(F=-1\). But \(p(t,t-1)=(t-1)^2\), so the **full** coefficient is
\[
D=(s-1)^2+n^2-s^2-(n-1)^2=2(s-2)>0.
\]
Thus the hypothesis gives a uniform exclusion region and an exact explanation of its boundary. It supports Conjecture 1.3 without settling the remaining degrees and parameters.
