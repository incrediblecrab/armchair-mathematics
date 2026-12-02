REPORT:

**The rotation hypothesis holds.** Every \(n>1\) with \(n\equiv3,4,6\pmod7\) is represented by \(P\). This rules out counterexamples in three of the seven residue classes, without a size cutoff.

The exact enumeration gave **56 triples modulo 7 for each squared norm \(3,5,6\)**. Every one had exactly two sign vectors \(a\) for which all three coordinates of \(7R_a(v)\) were divisible by 7. Modulo 5, the triples of squared norm \(2\) with no zero coordinate were exactly the eight \(v=2s\), \(s\in\{\pm1\}^3\). Of the 64 pairs \((s,a)\), the 16 with \(a=\pm s\) fixed \(2s\) modulo 5; each of the other 48 produced a zero coordinate.

To see why these finite checks suffice, fix a covered \(t=20n+2\). Since \(t\equiv2\pmod4\), Legendre’s theorem gives an integral three-square triple \(v\). Suppose no such triple has a coordinate divisible by 5. Write \(v\equiv2s\pmod5\). Its two integral moves must then be \(R_s\) and \(R_{-s}\), since any other move would give the forbidden coordinate. Both preserve the norm and fix \(2s\) modulo 5, so the same reasoning makes **every iterate \(R_s^j(v)\) integral**. The integral sphere is finite and \(R_s\) is invertible, so \(v\) is periodic.

The computed characteristic polynomial of \(R_s\) is \((X-1)(X^2-\tfrac27X+1)\), and \(R_s\) fixes \(s\). Neither quadratic root is a root of unity: otherwise its sum with its inverse, \(2/7\), would be a rational algebraic integer. Thus a periodic vector lies on the axis, so \(v=ks\) for an integer \(k\). But \(3k^2\not\equiv2\pmod4\), contradicting \(\|v\|^2=t\).

Hence some triple has a coordinate \(5w\), giving \(t=u^2+v^2+25w^2\). Proposition 7.1 then gives the representation by \(P\). **No counterexample was found; this argument leaves \(n\equiv0,1,2,5\pmod7\) unresolved.**
