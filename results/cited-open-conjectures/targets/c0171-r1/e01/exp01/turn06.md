REPORT:

**No counterexample exists in the proposed bag-chain family.** For every permitted even length \(L=2r\), every width vector with an enlarged interior bag, and every allowed choice of internal degrees and interfaces, the certified bound is
\[
R-\mathrm{rad}\ \ge\ \frac{77\,227\,188}{268\,435\,456}>0.28769.
\]
Here \(\mathrm{rad}=r\): the end bags are \(2r-1\) steps apart, and a middle vertex reaches every bag within \(r\) steps under the stated middle-bag conditions. This rules out the hypothesis, not counterexamples among other graphs.

**Widths at most 4096.** An integer dynamic program bounded \(R-L/2\) by subtracting \(1/2\) per bag and rounding each Randić contribution *down* in units of \(2^{-28}\). It tracked width, interface edge count, and degree in bins, using lower edge counts and upper degrees in each weight. Its Bellman update reached a fixed point after seven rounds, so the bound covers **all lengths**, not just seven rounds of chain growth. It returned the bound above for whole chains. For a run of low-width bags with arbitrary external attachments, it returned the lower bound \(b=-864\,657\,572/2^{28}\) after discarding all contributions incident to the run’s endpoint bags.

**Larger widths cannot close the gap.** Let \(H=\{i:a_i>4096\}\), \(h=|H|>0\), and \(M_i=\max_{|j-i|\le2}a_j\). Assign half of each edge weight to each endpoint. Bag \(i\) receives at least \(a_i/(2\sqrt{3M_i})\), since every neighbor has degree at most \(3M_i\). Put \(x_i=\sqrt{a_i/4096}\) and \(y_i=\sqrt{M_i/4096}\) for \(i\in H\). Each excess \(x_i-1\) can contribute to at most five neighborhood maxima, so \(\sum y_i\le5\sum x_i-4h\). Cauchy–Schwarz then gives \(\sum x_i^2/y_i\ge16h/25\), using \(u^2/(5u-4)\ge16/25\) for \(u\ge1\). There are at most \(2h\) low-width runs. Combining their certified bound with the high bags’ shares gives
\[
R-L/2\ \ge\ h\left(\frac8{25}\sqrt{4096/3}-\frac12+2b\right)>3h.
\]

The closest explicit witness found in the width-\(6\), radius-\(32\) search had widths \((1,1,1,2,1,1)\), no internal edges, and complete interfaces. Its radius is \(3\); its edge degree products are \(2,3\), and five copies of \(6\). Thus its exact gap is \(1/\sqrt2+1/\sqrt3+5/\sqrt6-3\approx0.325699\). Adding pairs of singletons along its unchanged arm preserves that positive gap rather than driving it toward zero.
