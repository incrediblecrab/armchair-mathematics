REPORT:

**Double insertion does not preserve stability in either prefix parity. No counterexample to the paper’s row conjecture was found.**

Take the stable, \(Y,Z\)-symmetric input \(H_k=[X(Y+Z)]^k\) and the pencil \((X,Y,Z)=(s+2,s+1,s-1)\). This is a variance-box endpoint: \(X\) has mean \(2\) and variance \(0\), while \((Y+Z)/2\) has mean \(0\) and variance \(1\), the minimum for that mean on \(\{-1,1,2\}\). Thus a nonreal zero here rules out a common interlacer for the endpoint polynomials.

I verified the proposed second-order insertion identity on all quadratic jets in both parities. Writing \(q=2s(s+2)\), the exact output on this pencil is \(T_pH_k=4(s+2)q^{k-2}f(s)\) for the witnesses below.

| Prefix parity | \(k\) | Residual \(f(s)\) | Sturm variations at \((-\infty,+\infty)\) |
|---|---:|---|---|
| Even | 53 | \(23004s^4+46008s^3+53s^2-44944s-22048\) | \((3,1)\) |
| Odd | 153 | \(189419s^4+380680s^3+3225s^2-373932s-186048\) | \((3,1)\) |

Both quartics are squarefree, so each has exactly two real zeros and one nonreal conjugate pair. Isolating the discriminant in \(k\) shows that, on this fixed pencil, the failure persists for every integer \(k\ge53\) in even parity and \(k\ge153\) in odd parity.

**These inputs are not tree prefixes:** \(H_k\) is divisible by \(X\), whereas the weakly increasing path contributes to row \(i=0\) for every multiset. To test actual trees, I computed every nonconstant row for the compositions \((r,1^a,2)\) with
\[
(r,a)=(130,0),(124,6),(212,0),(200,12),(591,0),(585,6),(613,0),(601,12).
\]
The insertion recurrence agreed with literal plane-tree enumeration on five small instances. Exact rational sign meshes and Descartes isolation certified **198,446 simple negative zeros across all 1,552 nonconstant rows** of the eight target compositions. The unrestricted stability hypothesis is therefore false, but the reachable rows tested support the conjecture.
