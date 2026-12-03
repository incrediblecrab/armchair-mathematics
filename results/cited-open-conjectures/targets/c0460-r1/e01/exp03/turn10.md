REPORT:

**No counterexample.** Unequal stretching cannot produce a failure at arbitrarily large lengths on any fixed topology. Exact computation also ruled out **every** positive integer length assignment on all 995 connected simple bases with 2–7 vertices and on 4,096 high-degree four-port wheel configurations. This favors the inequality without proving it for arbitrary bases.

**Exact minima.** Write \(M=R-\mathrm{rad}+1\), so a counterexample needs \(M<0\). Across all subdivisions of the 995 small bases, the minimum was \(\sqrt2-\tfrac12\), attained on \(P_4\). For wheels with \(h\in\{10,13,16,24\}\) rim vertices, exact optimization found the same minimizing pattern each time: give two consecutive spokes and the rim edge between them length two; leave every other edge at length one. The radius is \(3\), and the minimum is
\[
M=\frac{h-1}{3}-2+\frac4{\sqrt6}
  +\frac2{\sqrt{2h}}+\frac{h-2}{\sqrt{3h}}.
\]
In particular, the \(h=10\) minimizer retains the potentially problematic degree pair \((3,10)\). Its edge-degree products \(6,9,20,30\) have multiplicities \(4,9,2,8\), respectively, giving \(M=1+4/\sqrt6+2/\sqrt{20}+8/\sqrt{30}>0\).

**Why the length search is finite.** Shortening a thread from \(L\ge4\) to \(L-2\) removes exactly \(1\) from \(R\) and cannot increase \(M\). Indeed, in the reverse direction, inserting two vertices raises the radius by at most one: take a BFS tree from a center and either stretch its edge, increasing tree diameter by at most two, or, if it omits the edge, attach one new leaf at each endpoint. Thus any failure on a fixed base survives compression to lengths in \(\{1,2,3\}\).

There is also an explicit **large-length exclusion**, independent of the other lengths. Keep one thread of length \(L\) and compress all others. For a base with \(n_0\) vertices and \(m_0\) edges, deleting the retained thread’s interior leaves at most \(N=n_0+2(m_0-1)\) vertices. Take \(L\ge2N\).

- **Bridge thread:** If its two sides have heights \(h_1,h_2\) from their ports, then \(D=L+h_1+h_2\) is the diameter, and a midpoint on the thread gives \(\mathrm{rad}=\lceil D/2\rceil\). Yang–Lu yields \(M\ge\sqrt2-\tfrac12\).
- **Nonbridge thread:** Let \(d\) be the port distance after removing the thread. Either port has eccentricity at most \(\lfloor(L+d)/2\rfloor\). Replace the thread by a two-edge pendant path at each port to form \(T\). The tips are distance \(d+4\), and exact edge accounting gives \(R=R(T)+(L-2)/2-\sqrt2\). Yang–Lu on \(T\) therefore gives \(R\ge(L+d)/2\), hence \(M\ge1\).

Undoing the other compressions cannot lower these margins. Thus even the path and circle profiles that tie at leading order are safe once one thread is sufficiently long; the unresolved case is a finite compressed assignment on an untested base.
