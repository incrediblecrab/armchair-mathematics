REPORT:

**The square-root cutoff holds for every \(n\ge4m\). No counterexample to Conjecture 1.3 was found.** A negative **width-aggregated** interior split requires both \(T<S\) and \(k^2<4m\). The exact search and tail certificates rule out counterexamples for all \(m\le256\) in this region. Combined with the previous results, they also rule out all \(m\le96\) without the restriction \(n\ge4m\).

**Why the cutoff holds.** For a shape \(\lambda\) of width \(k\), tableau branching gives \(f^\lambda f^{\lambda+\square_1}\) width-increasing extensions of the \((f^\lambda)^2\) permutations of that shape. The mean number of increasing ranks is therefore
\[
L=\frac{f^{\lambda+\square_1}}{f^\lambda}
=(n+1)\prod_{i=1}^k\frac{h_i}{h_i+1}.
\]
The hook-shape column heights majorize those of \(\lambda\), which majorize the constant vector \((n/k,\ldots,n/k)\). Adding the decreasing staircase preserves these comparisons for the first-row hooks. Concavity of \(\log(h/(h+1))\) then gives
\[
\frac nk\le L\le\frac{n(n+1)}{n+k^2},
\qquad \bar e=n+1-L\ge\frac{(n+1)k^2}{n+k^2}.
\]
I independently checked the branching identity and both bounds on all 46,233 permutations of sizes 1 through 8, grouped into 66 shapes.

The mean split contribution is \(\bar eS+(L-1)T-(C-T)\). If \(T\ge S\), its first two terms total at least \(nS\). If \(T<S\) but \(n,k^2\ge4m\), then \(\bar e\ge(4m+1)/2>2m-3\). In either case \(C-T\le(2m-3)S\) rules out negativity. Thus a counterexample in this region also requires **\(d\le m-1+\lfloor\sqrt{4m-1}\rfloor\)**.

**Exact search.** For \(S>T\), writing \(r=k^2\), the cleared candidate test was
\[
Tn^2+(T+rS-C)n+r(S-C)<0.
\]
For \(S\le T\), it was \(n((k-1)S+T)<k(C-S)\). After the known degree and deficit exclusions, no interval survived for \(24\le m\le45\) and \(n\ge\max(193,4m)\). The first survivor was \((m,d,j,k)=(46,13,8,5)\), \(193\le n\le206\).

Through \(m=256\), there were 2,897 surviving \((m,d)\) panels in the far region. **All were certified nonnegative**, including the panel ending at \(n=333819092767454880229302526\). To cover entire intervals, I bounded a positive band of widths \([\ell,b]\) using its total count \(U_b-U_{\ell-1}\). The nondecreasing exact moment ratio of \(U_b\) supplied a lower growth rate at least as large as every subtracted term’s spectral upper bound. This certified 2,856 panels using anchor rows through 256; row 288 certified the remaining 41.

Direct Gessel convolutions found **70,740 positive full coefficients** for \(24\le m\le96\), including 40,043 at \(n\ge4m\). In the far-region split audit through \(n=384\), 14,077 of 15,089 candidate coefficients had a genuinely negative split, but none had negative \(D\). For example, at \((m,n,d)=(47,193,13)\) the \(k=5\) split was negative, yet \(\lfloor10^{12}D/R\rfloor=8304397176723\): the full difference exceeded \(8R\). The cutoff is therefore useful for excluding cases, but a surviving negative split is not evidence of a negative coefficient. The results favor the conjecture without proving it globally.
