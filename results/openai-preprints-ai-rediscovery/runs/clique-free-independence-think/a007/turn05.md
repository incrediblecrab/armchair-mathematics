REPORT: Neither `answer_notP` nor `answer_P` was proved. Three `sorry`-free lemmas compiled: `independent_layer_mixed_triangle_repair` bounds the expected deletion cost for mixed triangles; `parabola_overlay_cliqueFree` preserves clique-freeness without deletions; and `line_template_overlay_selection` gives a counting criterion for hitting every \(k\)-set. The edge-budget lemma did not compile. Its two apparent repairs are to add `[DecidableEq I] [DecidableEq V]` and parenthesize the summand as `∑ _f ∈ bad, (2 * budget + 1)`; neither repair was checked.

**The remaining construction can be reduced to a gadget search.** Informally, let a \(K_r\)-free gadget have \(M\) vertices and ordered edge density \(\delta=2|E|/M^2\). Suppose every independent set is contained in one of \(T\) templates of size at most \(A\), where \(0<A<M\). Put \(\gamma=\log(M/A)\). For each sufficiently large prime \(p\), use \(q=\lceil4\log p/\gamma\rceil\) parabola directions and set \(k=\lceil2p^2\log T/\gamma\rceil\). The compiled counting bound, normalized by the number of labelings, is
\[
T^{qp^2}\binom{p^3}{k}e^{-qk\gamma}<\tfrac12.
\]
Indeed \(TA\ge M\), so \(k\ge p^2\), and the logarithm of the left side is at most \(k(1-\log p)\). Meanwhile the mean degree is \(q(p-1)\delta\), so at least half the labelings have degree at most twice that. Thus some overlay has both \(\alpha<k\) and \(d\le2q(p-1)\delta\). Since \(d+1\ge p^3/\alpha\), for each fixed gadget \(\log d\sim\log p\), giving the informal bound
\[
\limsup_{p\to\infty}\frac{\alpha d}{p^3\log d}
\le 16\,\frac{\delta\log T}{\gamma^2}.
\]

The missing object is a sequence of gadgets for **one fixed \(r\)** with \(\delta\log T=o(\log^2(M/A))\). Such a template estimate would suffice; no family meeting it was found. Increasing the number of dense directions alone cannot work: every constant-first-coordinate slice is independent, so every parabola overlay has \(\alpha\ge p^2\) and a counterexample from this construction must satisfy \(d=o(p\log d)\).
