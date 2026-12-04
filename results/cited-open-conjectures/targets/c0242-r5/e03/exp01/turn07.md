REPORT:

**The two even centered moments force reflection at \(n=8197\).** Exact computation found that the only ternary vector \(a_k=F(k)-F(8197-k)\) satisfying \(\sum b_ka_k=\sum b_k(8197-2k)^2a_k=0\) is \(a=0\). No counterexample was found, and no search cutoff remains at this size.

Modulo \(1171\), the zeroth moment reduces to
\[
a_0-7a_{1171}+21a_{2342}-35a_{3513}\equiv0.
\]
The left side has magnitude at most \(64\), and each coefficient magnitude exceeds the sum of its predecessors, so all four entries vanish. That excludes first nonzero index \(t=0\). For \(1\le t\le4098\), reflection permits normalization to \(a_t=1\). The initial block searches excluded **4,013** indices; sparse modular constraints excluded **42** more; larger exhaustive joins excluded the final **43**. For example, at \(t=189\), the successive Lucas strips ending at \(204,234,246,248\) left exactly \(1,\ 3{,}250{,}592,\ 27{,}271,\ 0\) ternary prefixes.

A deficit of at least four would therefore require a reflected profile. Its interpolant is even about \(8197/2\), so degree at most \(8193\) means degree at most \(8192\). Restriction to \(0,\ldots,8196\) retains every value seen on the first half-grid, so it remains nonconstant and would have deficit at least four. The research log reports that case exhaustively excluded. Thus **\(\Delta(8197)\le3\)**, and the least possible counterexample moves to **\(n\ge8198\)**. The computation settles the stated hypothesis at this size, not the universal conjecture.
