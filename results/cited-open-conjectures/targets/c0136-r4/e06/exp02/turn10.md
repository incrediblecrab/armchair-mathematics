REPORT:

No counterexample was found. The maximally resonant ranked-tree test rules out an excess for \(g=q(p-1)/2\), \(p\le q<2p\), and every \(n\le q+1\). In particular, at \((g,p)=(12,5)\), any excess must come from at least eight marks.

The cancellation is exact. At \(m=n-1=q\), only the allocation \(k_0=0,\ k_1=\cdots=k_q=(p-1)/2\) reaches the raw exponent \(q+\nu_p(q!)\). After removing common leaf and root factors, its leading history sum modulo \(p\) is \(q!(\sum_i x_i^p)^{q-1}=0\). For \(m<q\), padding by zero allocations shows that the raw maximum is unattainable. Since \(\nu_p(q!)=1\) in this range, no excess survives.

Coefficientwise computation extended the exclusion for **every** \(n\le q+1\) through \(q=14\) at \(p=5\) and \(q=20\) at \(p=7\). At \((p,q)=(5,10)\), cancellation between allocations was necessary: one ranked word had 76,140 nonzero monomial orbits in its leading residue. Yet grouping the 72 remaining potentially excessive words by \((k_1,\ldots,k_{10})\bmod 5\) gave 24 classes, each identically zero as a polynomial—not merely zero at sampled weights.

At the larger-slack case \((g,p)=(50,5)\), all 61 eligible tuples \((2^{24},a,125-a)\), \(2\le a\le62\), had denominator exponent at most 25; exactly 25 attained it. One exact certificate is
\[
12^{50}125!\,\langle\tau_2^{25}\tau_{123}\rangle_{50}
\equiv 7\cdot5^6\pmod{5^9}.
\]
Since \(\nu_5(125!)=31\), this integral has valuation exactly \(-25\). The evidence favors the conjectured exponent. It does not bound the untested tuples or establish equality for \(D_{50}\).
