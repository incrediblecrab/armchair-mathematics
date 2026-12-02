REPORT:

**The disconnected union is a counterexample to the literal statement under §2.2:** it has **96 red mutations**, not \(h_\Gamma n=3\cdot6=18\), in its least global period. It is not a counterexample if the conjecture is restricted to connected systems.

Take black vertices \(b,p,q\) and white vertices \(w,u,v\), with red arrows \(w\to b,\ u\to p,\ v\to q\) and blue arrows \(p\to v,\ q\to u\). Use no frozen vertices and set \((b,w;p,q,u,v)=(1,3;1,2,3,5)\). Thus \(\Gamma=3A_2\), so its common Coxeter number is \(3\).

The exact certificate from (2.2) is below. Each tuple lists the signed gaps \(\Gamma\text{-sum}-\Delta\text{-sum}\) in vertex order, mutating black before white.

| Component | Successive gap tuples over one labeled period | Reds |
|---|---|---:|
| Edge \((b,w)\) | \((3,2),\,(-1,-2),\,(1,3),\,(2,-1),\,(-2,1)\) | 6 in 5 sweeps |
| Square \((p,q,u,v)\) | \((-2,2,1,-1),\,(2,-2,-1,1)\), repeated three times | 12 in 6 sweeps |

Symbolic rational exchange gives the identity on the edge after 5 sweeps and on the square after 6, so 30 sweeps is a period for **all** labelings. Exact iteration gives first labeled returns of 5 and 6 for the specified components, hence 30 for their union. The minimum absolute gap is 1. The global count is therefore \(6\cdot6+5\cdot12=96\) red, 84 blue, and no ties. The predicted 18 is obtained by counting each component once in *its own* period, not in any period of the union.

**Scope is decisive.** Section 2.2 imposes neither connectedness nor a common \(h_\Delta\) in its definition of periodicity. But §1.3 introduces the statistic for a tensor product of Dynkin quivers. Here the factorization is \(A_2\otimes(A_1\sqcup A_2)\): the second factor is disconnected, with Coxeter numbers 2 and 3. Thus the literal global-period claim fails; the version for two connected Dynkin diagrams, or for systems requiring common Coxeter numbers in both directions, is untouched.
