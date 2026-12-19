REPORT:

**No eight-point counterexample exists.** The exact enumeration leaves zero incidence diagrams, before any real-coordinate realizability test. Thus every set of at most nine points in \(\mathbb R^3\) has an odd plane direction; a counterexample to Question 1.1 would need at least ten points.

The six-line/four-plane pattern is necessary, not an extra assumption. For an all-even set of size \(N\), take any two distinct secant directions \(d,e\). A generic normal perpendicular to \(d\) gives \(m_S=n_S(d)\), so \(n_S(d)\) is even and at most \(N-2\). Passing to the normal \(d\times e\) merges at least two occupied \(d\)-lines. By evenness and Proposition 7.3,
\[
4\le m_S(d\times e)\le n_S(d)-2\le N-4.
\]
This excludes \(N<8\) for spatially spanning sets and forces equality throughout at \(N=8\). Coplanar sets have a normal with \(m_S=1\), and odd \(N\) has a generic normal with \(m_S=N\).

**Exact enumeration.** Fix one secant direction and project along it onto its six occupied-line labels. Each secant direction of this quotient must partition the six labels into four blocks: one triple or two disjoint pairs, with the remaining labels singletons. Exact-covering the 15 quotient pairs gave **1,440** labeled possibilities: 1,320 with one triple class and 120 with three.

- If any spatial direction contains a collinear triple, distinguish it. **None** of the 1,440 quotient possibilities extended to a cover of the 28 spatial pairs.
- Otherwise distinguish the class \(\{01,23\}\). Exactly **8** quotient possibilities extended, giving **128** anchored covers in two relabeling orbits of sizes **32** and **96**.

For each orbit, I checked all **1,701** four-block partitions of the eight labels. A plane partition must contain either every pair of a spatial direction class or none; two distinct directions determine exactly one such partition, since they span a unique plane orientation. After fixing the partitions through the distinguished direction, **69 of the 91 direction pairs had no compatible partition** in each orbit. Hence neither orbit can be realized. This closes the eight-point hypothesis, not the general question.
