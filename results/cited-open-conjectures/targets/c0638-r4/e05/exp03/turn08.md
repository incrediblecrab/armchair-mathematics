REPORT:
**No counterexample.** The Charlier sign changes identified 157 occupation dips among 160 tested \((n,k)\) pairs, but **none survived conditioning on the maximum**. Including every width in the four quartic bands gave 200 distinct pairs. At 168 of them \(R(A)<1\); at all 200, \(R(P)=R(A)R(v)>1\). This mechanism looks unpromising, though the finite test does not prove Chen’s conjecture.

The deepest occupation dip was at \((530,34)\): \(R(A)<0.861\), yet \(R(P)>1.628\). The table gives exact floors of \(10^6(R-1)\) there and at the occupation minimizer of each quartic band.

| \(n\) | \(k\) | \(R(A)-1\), scaled | \(R(v)-1\), scaled | \(R(P)-1\), scaled |
|---:|---:|---:|---:|---:|
| 530 | 34 | −139613 | 893266 | 628943 |
| 625 | 42 | −106754 | 453281 | 298138 |
| 1296 | 58 | −85099 | 490072 | 363268 |
| 2401 | 88 | −59873 | 231744 | 157997 |
| 4096 | 117 | −46817 | 181849 | 126519 |

In each quartic band, \(R(P)\) **decreased strictly** with \(k\), rather than oscillating with \(R(A)\). The smallest actual ratio across all 200 pairs was at \((4096,120)\), where
\[
\left\lfloor10^{24}\bigl(R(P)-1\bigr)\right\rfloor=98524136917194659859879.
\]

For a direct integer certificate at an occupation dip, take \(n=4096,\ k=118\) and \(b_j=\lfloor10^{30}P_{4096,j}/4096!\rfloor\). The certified values are
\[
(b_{117},b_{118},b_{119})=
(54209855190049874643855800840,\ 
76881721396564774655628497052,\ 
97663597321051558103665249959).
\]
They satisfy \(b_{118}^2>(b_{117}+1)(b_{119}+1)\), proving the strict inequality for the actual LIS masses even though \(R(A)<0.958\).

The occupation counts used the full Bessel sum, not its final Charlier term. The LIS masses used Gessel’s coefficient formula (2.7): exact integer reconstruction at the 152 sign-change sites through \(n=1600\), and integer interval bounds with explicit Fourier truncation and alias errors throughout the four quartic bands.
