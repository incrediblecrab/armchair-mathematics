REPORT: Neither `answer_notP` nor `answer_P` was proved. `template_induced_counterexample_seed` compiled without `sorry`: its binomial budget guarantees a single \(m\)-vertex set containing no independent \(k\)-set and spanning at most \(L\) ordered edges. `induced_seed_graph_window` did not compile; the two remaining errors concern membership in an inserted finset and the cardinality of `univ \ lo`.

The missing construction has a concrete counting target. For an \(N\)-vertex host, let \(i_k>0\) count its independent \(k\)-sets, put \(\delta=2|E|/[N(N-1)]\), and set \(b=(\binom Nk/i_k)^{1/k}\). **It suffices to find hosts for one fixed \(r\), all \(K_r\)-free, with \(k\ge2\), \(b\to\infty\), and \(\delta k=o(\log b)\).**

Indeed, take the independent \(k\)-sets themselves as templates and \(m=\lfloor kb/(2e)\rfloor\). A uniform \(m\)-set contains at most \(\binom mk/b^k\le2^{-k}\) independent \(k\)-sets in expectation. Its expected ordered edge count is \(\delta m(m-1)\), so the compiled budget applies with \(L=\lfloor2\delta m(m-1)\rfloor\). The selected graph has \(\alpha<k\) and \(d\le2\delta(m-1)\). Turán’s bound gives \(d\ge m/\alpha-1\), hence eventually \(d\ge2\) and
\[
\frac{\alpha d}{m\log d}\le\frac{2\delta k}{\log(m/k-1)}\longrightarrow0.
\]
This last deduction is informal. No fixed-\(r\) host family meeting the counting target was established.
