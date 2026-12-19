REPORT:

**The 24-vertex parent has no avoiding extension on 28 vertices.** All 20,475 placements of four new vertices were ruled out with only the 276 old–old edges fixed. All 102 edges incident to a new vertex were free. This rules out the parent-extension hypothesis, not Conjecture 4.13; no counterexample was found.

The proposed twin colouring for classes \(1,8,9,14\) had **0 red \(\mathrm{MC}_4\)** on 20,475 four-sets and **12 blue \(\mathrm{AP}_9\)** on 6,906,900 nine-sets. Recolouring the free edges cannot repair that placement: even a single new vertex immediately after old vertex 1 is impossible. The individually feasible insertion gaps were exactly \(2\)–\(13\) and \(15\)–\(20\), where a gap counts the old vertices preceding the insertion. This left 5,985 four-vertex placements after checking obstructions involving just one new vertex; none extended.

The global UNSAT certificate used 164 order clauses and 304 independently validated forbidden-copy clauses, with **no placement assumptions or blocking clauses**. An independent checker verified 210 reverse-unit-propagation additions through the empty clause.

| Certificate | SHA-256 |
|---|---|
| CNF | `6f9a01be626e5106d68cbf418ce4280f481b13fc6a03bedaed2a34eab0f3c10b` |
| Checked proof | `7f8a87bac9ea9ae87bdb666910b1ccbdf3f8d913aecebf0772545c51b54d5eb5` |
