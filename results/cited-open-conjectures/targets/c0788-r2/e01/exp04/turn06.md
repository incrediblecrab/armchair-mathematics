REPORT:

**No counterexample was found.** In the exhaustive searches below, every admissible configuration had an \(n\)-point zero sum for **every** choice of horizontal offsets.

| Family | Orders \(n\) searched exhaustively |
|---|---|
| Five fibres, all admissible lengths | Every even \(n\) from 4 through 32, plus 36 and 40 |
| Six fibres, prescribed split | Every multiple of 4 from 4 through 52, plus 60 |

Across all 690 five-fibre length shapes and all 14 six-fibre cases, there was always a profile \(k\) with \(\sum k_i=n\), \(\sum h_i k_i\equiv0\pmod n\), \(P=\sum a_i k_i\) even, and \(W=\sum k_i(L_i-k_i)\ge m-1\). This certifies an actual zero sum: the attainable index sums are consecutive from \(B=\sum_i\binom{k_i}{2}\) through \(B+W\), so they include \(-P/2\bmod m\).

The four-full-fibres-plus-singleton search covered **97,852,277,280 normalized ordered extensions**, including every even \(n\le200\) starting at 4, every \(n=2p\) for prime \(p<200\), and every \(n=2pq\le800\) for primes \(p,q\le23\). Of 375,646,151 ordered bases, only 29,492 needed the singleton. All of those had four projected labels forming two cosets of an order-two subgroup, and every admissible singleton completed a zero sum.

Two exact checks at \(n=70\) show why the mixed selections matter. The prescribed-height-order example with orders \((1,5,7,35,70)\) had **2,785 successful profiles**. A closer case was \(L=(35,35,35,30,6)\), \(a=(0,1,0,1,0)\), \(h=(0,0,1,1,2)\): pointwise subset counting gave **no** zero sums using 0, 1, or 2 points from the fifth fibre, but **1,016,600** using exactly 3. One witness takes horizontal coordinates \(\{0,1,3\}\) at height 0, every available point except \((0,1)\) at height 1, and \(\{0,2,4\}\) at height 2. Its 70 points sum to \((2100,70)\equiv(0,0)\pmod{70}\).

These fibre constructions look unpromising as counterexamples. The evidence supports the conjecture but does not settle it outside the tested families and orders.
