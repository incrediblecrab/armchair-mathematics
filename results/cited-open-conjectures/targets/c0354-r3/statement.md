> Frankl’s Intersection-Union Product Conjecture, first appeared in [8] in the \(p = q = 2\) case, asserts that such a construction always attains the maximum.

- “Let \([n] = \{1, 2, \ldots, n\}\), and let \(2^{[n]}\) denote its power set.”
- “A family \(\mathcal F \subseteq 2^{[n]}\) is called \(p\)-intersecting if \(|F \cap F'| \ge p\) for every \(F, F' \in \mathcal F\). It is called \(q\)-union if \(|F \cup F'| \le n - q\) for every \(F, F' \in \mathcal F\). A family with both properties is called a \((p, q)\)-family.”
- “For \(\mathcal F \subset 2^{[n]}\), define its uniform measure as
  \[
  \mu(\mathcal F)=\frac{|\mathcal F|}{2^n}.
  \]”
- “Let \(n, p, q\) be positive integers, \(n \ge p + q\). Determine or estimate
  \[
  w(n,p,q):=\max\{\mu(\mathcal F):\mathcal F\subset 2^{[n]}\text{ is both }p\text{-intersecting and }q\text{-union}\}.
  \]”
- “For the general case, there is a natural product construction. Partition \([n]\) into \(X\) and \(Y\), take a \(p\)-intersecting family \(\mathcal A \subseteq 2^X\) and a \(q\)-union family \(\mathcal B \subseteq 2^Y\), and define
  \[
  \mathcal A\times\mathcal B=\{A\cup B:A\in\mathcal A,B\in\mathcal B\}.
  \]
  Then \(\mathcal A\times\mathcal B\) is both \(p\)-intersecting and \(q\)-union.”
