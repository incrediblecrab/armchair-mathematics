REPORT:

No counterexample was found at \((k,\ell)=(4,9)\). The exact lower certificate proves \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_9)\ge 28\), so the conjectured value cannot be too large at this pair. The search did not establish the matching upper bound.

**On 28 vertices, checked refutations exclude every normalized finite-\(p\) branch with \(q\ge13\) or \(d_R(28)\ge15\).** For \(q=13,14,15\), the search covered all 163, 64, and 22 possible normalized red neighbourhoods of 28, respectively; \(q=16,17\) were refuted without splitting by neighbourhood. For the degree test, no increasing red two-edge path can lie among the red neighbours of 28: it would close a red \(\mathrm{MC}_4\). Thus every red edge among those neighbours goes from an earlier source to a later sink. Exactly 139 source/sink words at degree 15 and 28 at degree 16 passed the internal \(\mathrm{AP}_9\) test. All were excluded. The last two degree-15 proofs reached the empty clause after 280,356 and 304,016 independently checked additions.

**The remaining search is \(q\le12\), \(6\le d_R(28)\le14\), with finite \(p\) computed after normalization.** The lower degree bound follows because the blue neighbours of 28 other than \(q\) cannot contain a blue \(\mathrm{AP}_7\): prepending \(q,28\) would give a blue \(\mathrm{AP}_9\). By \(R(4,7)=21\), there are at most 20 such neighbours. The \(p=28\) branch is possible only for \(q\le2\). Normalization therefore narrowed the search, but the surviving branches leave upward failure unresolved.

**Rebuildable lower certificate.** On \([27]\), colour \(ij\) red for \(i<j\) iff bit \(j-i-1\) of hexadecimal row \(i\) is set, least significant bit first:
```text
1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 7ffc0 34fff 3fec0
ffe0 7ff0 7f00 3fb0 1fc0 7e0 4b0 258 12c 96 4b
0 0 0 0 0 0 0
```
This normalized colouring has \((q,p,d_R(27))=(1,8,12)\) and 190 red edges. Direct enumeration found **0 red \(\mathrm{MC}_4\)** on all 17,550 four-sets and **0 blue \(\mathrm{AP}_9\)** on all 4,686,825 nine-sets, using path order \(1,9,2,8,3,7,4,6,5\).
