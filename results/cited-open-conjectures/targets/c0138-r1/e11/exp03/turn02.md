REPORT:
**No septic counterexample exists for the shared test with \(2\le q\le4096\).** The \(D\ge2q\) search found zero wins. Together with the supplied \(D<2q\) exclusion, this closes the denominator window for every radicand \(k\), without a height cap. It does not settle the conjecture outside this window.

A winner needs \(D^3p^3k<q^{11}\). Since \(p>q\) and \(k>p^7/(2q^7)\), it must have \(D^3<q^8\) and, when \(D\ge2q\), \(4p^{10}<q^{15}\). The search enumerated all **365,620,027** pairs in that numerator range. With \(B=\lfloor\sqrt[3]{q^8-1}\rfloor\), **234,122** passed the two-sided \(p^7\bmod q^4\) sieve, including **14,437** with \(\gcd(p,q)=1\). After exact nearest-\(k\) reconstruction, **none** of those 14,437 had \(2q\le |p^7-kq^7|\le B\). Thus every primitive modular survivor failed a necessary defect bound before convergence even mattered.

As a cross-check, retaining \(D\ge2q\) but not requiring \(D\le B\) or convergence gave 10,163 tests with admissible \(k\): **zero wins and zero ties**. The largest \(M^2/P^3\) was \(8293509467471872/203308249549542954585254942625\), at \((p,q,k,d)=(28,15,79,-4962113)\).
