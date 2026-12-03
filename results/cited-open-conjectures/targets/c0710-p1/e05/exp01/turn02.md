REPORT:

**No counterexample.** The exhaustive sweep found no win for any reduced step \(262145\le q\le1048576\). Combined with the earlier sweeps, this excludes every reduced step \(q\le1048576\) for every \(N\ge6\). It does not settle the conjecture for larger steps.

González-Jiménez and Xarles’s Theorem 1(S) uses the same integer progressions and the same indices \(0\le n<N\). Direct square testing gives the 12th and 13th benchmark hits at indices 51 and 57. Thus their result through \(N=52\) makes \(k=13\) the first necessary test. At the other end, the sweep found \(\min_q(2q-3R(q)^2)=486768>0\), so the period bound excludes \(k>R(q)\) throughout the interval.

**The divisor test was effective:** only 1,821 of 1,785,676 eligible \((q,k)\) pairs survived, across 621 steps. Factoring 3,792 products \(qd\) recovered 69,336 primitive close pairs in 63,394 residue classes. The search checked 13,521,472 windows, including 2,534,301 crossing a period boundary. Later translates cannot improve a span: adding \(q\) to both endpoint roots \(u<v\) increases their index span by \(2(v-u)\).

The smallest tested margin \(\mathrm{span}-H(k)\) was **\(+842\)**. For \(361+360360n\), 13 squares occur at indices \(0,9,23,26,73,134,187,267,277,340,461,636,899\). Their span is 899; a win at \(N=H(13)=57\) requires a span of at most 56. The filter is promising for extending the cutoff, but this interval produced no candidate.
