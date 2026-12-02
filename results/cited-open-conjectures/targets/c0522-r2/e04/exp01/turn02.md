REPORT:

**None of the 702 tested graphs is minimally 5-extendable.** The fixed internal edge \(e=0^+0^-\) had no witness. In fact, a Tutte obstruction argument rules out both bases for **every** signing, not just the tested weights. This excludes the proposed family, not the general conjecture.

I fixed the lexicographic Kruskal spanning tree of \(K_{10}-B\) and tested all 26 one-cross and 325 two-cross choices per base. For each graph, all 43,758 ten-sets \(S\) containing \(e\) had \(P(S),P(S^c)>0\). The exact minima of the deletion count \(P(S)-P(S\setminus V(e))\) were:

| Base | One cross | Two crosses |
|---|---:|---:|
| \(C_3\cup C_7\) | 18 | 12 |
| \(C_5\cup C_5\) | 12 | 6 |

The planted transversal did force a signed edge. With fibers numbered from 0 and only pair \((1,4)\) crossed for \(C_3\cup C_7\), take \(S\) to use \(+\) on the first cycle and \(-\) on the second. For \(f=1^+4^-\), the counts \((P(S),P(S\setminus V(f)),P(S^c))\) were \((15,15,15)\). For \(C_5\cup C_5\) with only \((1,5)\) crossed, the analogous counts were \((9,9,9)\). All 184,756 ten-sets were matchable in both graphs, but witness coverage **(internal, full join, signed)** was only **(0/10, 2/40, 2/70)** and **(0/10, 0/40, 2/70)**, respectively.

**Why no signing can work:** Suppose an internal edge \(xy\) were forced in a matchable ten-set \(S\). By Tutte’s theorem, some \(U\subseteq S\) leaves at least \(|U|+2\) odd components in \((G[S]-xy)-U\). Restoring \(xy\) must reduce that count, so \(x,y\notin U\) lie in distinct odd components. Every other vertex sees at least one of \(x,y\), so there are only those two components; hence \(U=\varnothing\). Neither cycle-neighbor fiber can contribute a vertex to \(S\), since it would join \(x\) to \(y\). Each of the other seven fibers can contribute at most one: taking both joins \(x\) to \(y\) through that fiber’s internal edge. Thus \(|S|\le 2+7=9\), a contradiction.
