REPORT:

No counterexample was found. The endpoint-lattice search independently verified \(\Delta(n)\le 3\) for every \(1\le n\le512\) and extended that check consecutively through **\(n=1352\)**. In every completed dimension, the empty support was the only profile with \(F(0)=0\) whose four integer moments vanished. Complementation covers nonconstant profiles with \(F(0)=1\).

The search used Hermite normal forms of the remaining interval’s moment lattice to reject impossible endpoint assignments. It retained every matching assignment and required exact integer cancellation at the final block. Direct enumeration agreed through \(n=14\). The distinction between a lattice match and a solution mattered: at \(n=1150\), **2,097,217** assignments survived after peeling 22 weights from each end, but only the empty support completed.

The pruning is effective for finite verification, but the frontier can grow sharply. At \(n=1353\), the run timed out joining depths 5 to 27; that dimension is **unresolved by this experiment**, not a candidate counterexample. The evidence favors the conjecture without proving it or independently reaching the paper’s reported bound of \(8192\).
