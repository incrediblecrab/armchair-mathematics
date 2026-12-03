REPORT:

**The proposed \((3,16)\) family is ruled out.** In every strongly 3-connected completion satisfying the degree requirements, deleting the fixed arc \(e=Q_1\to P_1\) preserves strong 3-connectivity. None of the 224 light matchings reaches the joint-witness stage.

The unrestricted enumeration found **9,253** ordered cuts \((X,S,Y)\) with \(|S|=2\) for which \(e\) was the only heavy arc from \(X\) to \(Y\). Across all matchings, 561,694 matching–cut pairs had no crossing light arc; 97,904 also passed the individual row and column capacity tests. **Zero survived the connectivity test.** No symmetry was imposed on a separator.

There is a short certificate for the zero count. Put \(W=X\cap P\) and \(Z=Y\cap Q\). If both are nonempty, strong 3-connectivity requires at least three external out-neighbors of \(W\) and three external in-neighbors of \(Z\). The first count is at most \(|S\cap P|\) plus the number of light arcs starting in \(W\); the second is at most \(|S\cap Q|\) plus the number ending in \(Z\). No light arc can count twice, since it would cross from \(X\) to \(Y\). The two counts therefore sum to at most \(2+3=5\), but must sum to at least six.

That leaves exactly two cuts. If \(W=\varnothing\), the arcs \(Q_1\to P_0,P_2\) force \(S=\{P_0,P_2\}\). Every other \(Q_i\) has a heavy arc to a head outside \(S\), so \(X=\{Q_1\}\). The sole-crossing condition then gives \(d^+(Q_1)\le3\), contradicting \(d^+(Q_1)\ge4\). Dually, if \(Z=\varnothing\), then \(S=\{Q_0,Q_2\}\) and \(Y=\{P_1\}\), contradicting \(d^-(P_1)\ge4\).

Thus the fixed arc alone prevents minimality. This excludes the specified host, not the general \(k\ge3\) analogue; no counterexample was found.
