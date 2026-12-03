REPORT:

For every \(n\ge7\), \(KG(n,2)\) has longest induced path order \(L=5\) and cop number \(c=3\). **The family attains the conjectured bound at \(k=6\); no parameter gives a counterexample.**

**Path certificate.** Vertices are pairs of labels from \([n]\), adjacent exactly when disjoint. Exact enumeration for \(7\le n\le12\) gave \(n(n-1)(n-2)(n-3)(n-4)\) ordered induced \(P_5\)'s and zero induced \(P_6\)'s. The \(P_5\) witness is \(12,34,15,23,14\), where \(12=\{1,2\}\). The zero count at \(n=12\) rules out a \(P_6\) for every larger \(n\): six pairs use at most twelve labels.

**Game certificate.** A robber pair is safe if it meets both cop pairs and equals neither. At \(n=7\), enumeration found at least **four** safe starts for every two-cop placement, including coincident cops. From a safe pair \(R\), neither cop can move onto \(R\). For every two new cop positions other than \(R\), enumeration found at least **one** safe pair disjoint from \(R\), hence a legal robber move restoring safety. Both checks extend to every \(n\ge7\): \(R\) and the two cop pairs use at most six labels, so the robber can choose a response within any seven-label set containing them. Thus two cops cannot win. Three cops at \(12,34,56\) win on their first turn, since no robber pair meets all three.

The gap \(L-c=2\) is therefore constant even as the graph order \(\binom n2\) grows.
