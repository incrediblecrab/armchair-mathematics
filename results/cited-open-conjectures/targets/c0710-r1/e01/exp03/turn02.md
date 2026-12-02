REPORT:
**No counterexample for \(2\le h\le12\)** (\(4\le m=2^h\le4096\)). In every run, the first \(m\) primes starting at or above \(m^3\) met the spacing condition, the exact gcd was \(G=q\), and the span exceeded the benchmark: \(b_m-S<0\).

For \(h=3\), the first test with \(b_m\ge6\), the primes ran from \(521\) to \(571\), \(b_8=22\), and \(b_8-S=-1567387893182901575953\). Direct counting gave \(Q(22;q,1)=1\) versus \(Q(22;24,1)=7\). In fact, for every \(3\le h\le8\), index \(0\) was the **only** square index before \(b_m\), versus \(m-1\) squares for the benchmark.

The larger runs missed by more, not less: for \(h=10,11,12\), the exact spans satisfied \(249q/1000\le S<q/4\). To reconstruct every gap exactly, the maximizing row indices \(v\), in order from \(h=2\) through \(12\), were `2, 1, 8, 11, 63, 60, 170, 232, 889, 1949, 474`; then \(b_m-S=b_m-(x_v^2-1)/q\). The balanced signs produced neither a short span nor an enlarged gcd in these tests. This family looks unpromising, but the computation does not rule out larger \(h\) or prove the conjecture.
