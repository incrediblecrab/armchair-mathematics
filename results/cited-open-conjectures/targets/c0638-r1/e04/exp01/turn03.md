REPORT:

**All 48 requested gaps are strictly positive.** For \(n=m^6\) and \(k=2m^3+sm\), no interval contained zero. The nonzero-offset hypothesis holds on this grid; none of these pairs is a counterexample to Chen’s conjecture.

Let \(\Delta=p_{n,k}^2-p_{n,k-1}p_{n,k+1}\) and \(g=\Delta/p_{n,k}^2\). Each table entry \(d\) certifies the rational enclosure \(d/10^{12}\le g\le(d+1)/10^{12}\).

| \(m\backslash s\) | \(-6\) | \(-4\) | \(-2\) | \(-1\) | \(+1\) | \(+2\) | \(+4\) | \(+6\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 247933390066 | 158329952703 | 89687730661 | 66633581557 | 41589913023 | 35238368732 | 27604267014 | 23144316071 |
| 8 | 51265392463 | 34766853227 | 21011392572 | 16079851427 | 10381013996 | 8868954906 | 7029117336 | 5949882445 |
| 16 | 12167493887 | 8380418013 | 5148526735 | 3970880875 | 2589818594 | 2219012283 | 1765980022 | 1499788120 |
| 32 | 2998822010 | 2072671886 | 1278165889 | 987812545 | 646298230 | 554317701 | 441767113 | 375570384 |
| 64 | 746579405 | 516348007 | 318662256 | 246409874 | 161395711 | 138479093 | 110419194 | 93906824 |
| 96 | 331495815 | 229282017 | 141512916 | 109439441 | 71702587 | 61528293 | 49068031 | 41734174 |

The computation bounded the **fixed-\(n\)** cumulatives \(a_{n,j}=n![z^n]F_j(z)\) at \(j=k-2,\ldots,k+1\), using coefficient extraction with outward bounds for aliasing and omitted samples. Differencing consecutive intervals gave bounds for the three masses. The count gap in the conjecture is \((n!)^2\Delta\), so its sign is unchanged.

The relative gap strictly decreased as \(s\) increased in every tested row and as \(m\) increased at every tested offset. Its minimum occurred at \((m,s)=(96,6)\), hence \((n,k)=(782757789696,1770048)\). Even there the **absolute** gap satisfies
\[
0<
\frac{18246451785900127373201}{10^{52}}
\le \Delta \le
\frac{18246451973127043472140}{10^{52}}.
\]
The shrinking gaps support positivity at the tested offsets, not a sign change or a proof for untested pairs.
