REPORT:
No counterexample. The direct Fano construction tied the star bound at \(|D|=13,14,17\) but never exceeded it. Every nested star-trade pool had exact optimum \(8192\), one short of the required \(8193\).

For the direct test, I counted \(\left|\bigcup_W 2^{C_W}\right|\) by inclusion–exclusion, where \(C_W=\bigcap_{t\in W}(D+t)\), and checked each reported maximum by enumerating the distinct holes. The sweep covered all 49,864 blocks \(D\) up to translation and all five rotation types of doubled sites: \(\varnothing,\{0\},\{0,1\},\{0,2\},\{0,3\}\).

| \(\lvert D\rvert\) | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum generated holes | 1,024 | 1,920 | 8,192 | 16,384 | 16,384 | 22,528 | 131,072 |
| Block/profile pairs tying \(2^{\lvert D\rvert}\) | 0 | 0 | 2 | 5 | 0 | 0 | 1 |

The size-17 tie is an explicit **nonstar equality**, not a counterexample. Take \(D\) with rows \(\mathbb Z_7,\mathbb Z_7,L\), where \(L=\{0,1,3\}\), and use undoubled horizontal witnesses \(i-L\). The common block intersection for witness \(i-L\) contains both full rows and exactly point \(i\) in the third row. Thus the generated holes are arbitrary on the first two rows and have at most one point on the third: exactly \(2^{14}(1+7)=2^{17}\).

For the nested test, I checked 28 choices of \((u,v)\), both orientations of each Fano panel, both nonzero inner-panel heights, and all 21 stars: 4,704 cases. There were at most 247 holes in \(K\setminus S\), but at least 4,796 holes belonging **only** to the chosen star \(S\). Each such private hole is incompatible with every hole outside \(S\), since they share no placement. This gives a matching saturating \(K\setminus S\) in every case; the star itself attains \(8192\). Both proposed constructions are therefore ruled out as sources of strict excess. The unrestricted conjecture is not settled by this test.
