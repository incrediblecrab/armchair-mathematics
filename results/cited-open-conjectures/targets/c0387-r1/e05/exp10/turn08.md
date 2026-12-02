REPORT:

**No counterexample was found.** Across 9,358 closed-transfer profiles, all 170,488 nonconstant \(\gamma\)-coefficients were strictly positive. Every tested \(\gamma\)-polynomial also had only negative real roots, certified by exact root counts or rational sign changes.

| Closed-gate family | Coverage | Profiles |
|---|---|---:|
| \(123\mid456\) hub, \(1\le n\le12\) pair layers | Every repeat/switch pattern and both closure types | 8,190 |
| Same hub, \(13\le n\le24\) | All-repeat and all-switch patterns, plus every single change to either pattern, with both closures | 888 |
| \(135\mid246\) hub, one to three five-gate blocks | Every sequence of \(G=124\) or \(135\), and all 20 preimages of the hub’s odd side under closure | 280 |

**Exact starting case.** Take three nonnegative six-vectors of total two, in the inherited integer lattice. Impose equality of block totals between successive vectors cyclically for \(123\mid456,\ 14\mid25\mid36,\ 15\mid26\mid34\), with identity closure. This gives \(d=10\) and index three. The direct transfer trace gives \(L(0),\ldots,L(4)=(1,96,2415,28197,204006)\). In ascending degree, the Ehrhart numerator and its \(\gamma\)-vector are
\[
h^*=(1,85,1414,6747,11154,6747,1414,85,1),\qquad
\gamma=(1,77,924,1840,320).
\]
At every pair-word length tested, switching at every step and closing with all three pairs crossing the hub partition minimized **every** \(\gamma\)-coordinate among the tested profiles.

**All-length exclusion.** For arbitrary pair words, \(\gamma_i>0\) for every \(1\le i\le8\) whenever defined. Coupling the transfers at different masses by deleting uniformly chosen units gave sufficient length thresholds \(1,7,15,25,36,47,59,71\), respectively. Exact enumeration and outward-rounded bounds on the two halves of each word covered every shorter length. Thus an untested pair-word counterexample would require **both \(n\ge13\) and \(i\ge9\)**.

The closed-gate hypothesis looks unpromising: no profile reached the stage of needing a quadratic-triangulation certificate. The results favor the conjecture in these families but do not settle it.
