REPORT:

No counterexample. In all **2,066,456** prescribed Fano-majority trades, the exact minimum-cover weight was \(\tau=W\): admitting even one outsider made the family strictly smaller than the star. The maximum densities on these pools were \(2^{-15}\) at modulus 35 and \(2^{-36}\) at modulus 63.

| Modulus | Full rows of \(D\) | Trades tested | Largest outsider weight \(W\) | Smallest private-star weight minus \(W\) | Exact pool optimum |
|---:|---|---:|---:|---:|---:|
| 35 | \(\{0,1\}\) | 229,376 | 130,048 | 667,790 | \(2^{20}\) |
| 63 | \(\{0,1,3\}\) | 918,540 | 8,221 | 106,496,833 | \(2^{27}\) |
| 63 | \(\{0,3,6\}\) | 918,540 | 2,097,151 | 92,274,644 | \(2^{27}\) |

**Exact certificate.** For a hole \(H=G\setminus S\), let \(P(H)=\{t:H\subseteq D+t\}\). Two holes are compatible exactly when their masks intersect. I counted masks starting with the empty hole at mask \(G\); on processing a point \(x\), each mask \(P\) of weight \(w\) contributes \(w\) to \(P\) and \(w\) to \(P\cap(x-D)\), discarding empty masks. For the zero-centered star, every outsider is disjoint from the private mask \(\{0\}\). Its weight exceeded **all outsider weights combined** in every trade. Thus the conflict network can route all \(W\) units through that one private mask, while deleting all outsiders gives a cover of weight \(W\). This certifies the exact cut, not just an upper bound on the gain.

For a reproducible extremal case at modulus 35, take \(\delta=0\), lines \(i-L\), and singleton witnesses \(\{(i,1)\}\) at all seven sites. The full conflict graph had 544 outsider masks, 859 star masks, and 161,728 disjoint-mask edges. Its integer min-cut was **130,048**, against private-star weight **797,838**.

Changing the star center cannot rescue the trade: at modulus 35 the union of all eligible holes for either fixed line orientation weighed at most 284,416, below the private weight at every center. At modulus 63, even allowing singleton witnesses at arbitrary heights alongside the majority option, each fixed line admitted at most \(2^{22}\) holes, and \(7\cdot2^{22}=29,360,128\) was below the smallest private weight, 94,371,795. This rules out the proposed trade mechanism, not a counterexample from another family.
