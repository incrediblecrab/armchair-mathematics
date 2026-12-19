REPORT: No counterexample. For all three row supports, the minimum cut equaled one branch’s exclusive weight at both resolutions. A matching of **individual holes** gives a stronger result: for every odd \(q\ge3\) coprime to \(m\), no family drawn from these two branches beats \(2^{-|B|}\), even if it splits profiles.

| \((m,s,p;q)\) | Common holes | Minimum cut | Maximum family size | Density |
|---|---:|---:|---:|---:|
| \((13,3,7;3)\) | 2,048 | 129,024 | \(2^{17}\) | \(2^{-22}\) |
| \((11,1,6;5)\) | 1,024 | 16,776,192 | \(2^{24}\) | \(2^{-31}\) |
| \((13,1,0;5)\) | 512 | 17,179,868,672 | \(2^{34}\) | \(2^{-31}\) |

Third shifts genuinely helped: at exact shared-row resolution they rescued respectively 201, 71 and 2,346 signature pairs that neither branch shift covered. None reduced the cut.

**Matching certificate.** Orient the branches and pair their nonshared rows as follows. A starred pair ends at the right branch’s punctured row.

| Left shift → right shift | Left exterior row → right exterior row |
|---|---|
| \(0\to3\) | \(0\to9,\;1\to10^*\) |
| \(0\to1\) | \(0\to2,\;3\to5,\;6\to7\) |
| \(1\to0\) | \(2\to3,\;5\to0^*,\;7\to6,\;9\to8,\;11\to10\) |

Given a left hole \(X\), form its right partner \(Y\) by copying paired exterior rows and complementing shared rows in \(\mathbb Z/q\), with one exception. For a starred pair \(a\to v\), let \(u\) be the left punctured row, which is shared. If \(|X_a|\le(q-1)/2\), set \((Y_u,Y_v)=(\sigma(X_u),X_a)\), where \(\sigma\) exchanges \(\varnothing\) and \(\{0\}\) and fixes other sets. Otherwise set \((Y_u,Y_v)=(\overline{X_u},\overline{X_a})\). This is invertible: the size of \(Y_u\) distinguishes the two cases. It maps common holes onto common holes, hence pairs the exclusives bijectively.

For every matched exclusive pair, \(X\cup Y\) occupies every shared row and fills every ordinary shared row. Checking \(R+t\) and its puncture leaves only \(t\in\{0,3\},\{0,1\},\{0,1,11\}\), respectively. Both branch shifts fail: an occupied ordinary exterior pair crosses both supports; if only the starred pair is active, \(a\) excludes the right shift, and either occupied \(v\) or full \(u\) excludes the left. In the last case \(R+11\) contains no complete ordinary exterior pair and omits \(a=5\). Thus no translate of \(D\) covers a matched union.

At most one hole per matched pair can be kept, and one whole branch attains the bound \(2^{q|R|-1}=2^{|D|}\). This rules out the proposed trade, not unrestricted families for these blocks or the conjecture in general.
