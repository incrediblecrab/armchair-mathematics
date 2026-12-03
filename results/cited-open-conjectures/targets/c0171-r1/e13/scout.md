**I don’t know a counterexample.** Two natural subfamilies—the simple-cycle caps and the coincident-contact hub pairs—can be ruled out exactly. There is also a six-vertex marked piece that makes the Whitney-flip radius jump real, though it does not make the radius cross \(R\). No paper date was supplied, so the literature leads below are from 1973 or earlier; the certificates are calculated from the quoted definitions.

1. **Rooted caps: enumerate up to root orbits.** Harary and Palmer’s *Graphical Enumeration* (1973) is the classical lead. For the subdivision batch, take one edge per automorphism orbit of the core, subdivide it, and *then* take vertex-orbit representatives as roots. This retains roots inside the subdivided edge. An exact benchmark is the cap \(C_q\), rooted anywhere. Put \(h=\lfloor q/2\rfloor\) and attach the specified handle of length \(h+1\). The resulting graph has three \((2,3)\) edges, one \((1,2)\) edge, and \(q+h-3\) edges of type \((2,2)\). Hence
   \[
   \Delta=\frac{q-h-2}{2}+\frac3{\sqrt6}-\frac1{\sqrt2}.
   \]
   The minimum **among simple-cycle caps** occurs at both \(q=3\) and \(q=4\). It is \((\sqrt3-1)/\sqrt2>3/2-\sqrt2\), so neither these caps nor their even handle extensions are counterexamples.

2. **Two-terminal gluing: Whitney’s “2-Isomorphic Graphs” (1933).** Take two copies of the pentagon \(a,u,b,v,w,a\), each with a leaf \(z\) attached at \(w\); mark \(a,b\). In the straight gluing, \(a\) has eccentricity 2 and there is no universal vertex, so the radius is 2. In the crossed gluing, the two leaves are distance 5 apart and either terminal has eccentricity 3, so the radius is **exactly 3**. Both gluings have
   \[
   R=\frac6{\sqrt8}+\frac2{\sqrt6}+\frac2{\sqrt{12}}+\frac2{\sqrt3}
     =\frac3{\sqrt2}+\sqrt{\frac23}+\sqrt3>3.
   \]
   This gives a positive control for the flip search: it must detect a radius change without reporting a counterexample.

3. **False twins: graph composition.** Sabidussi’s *The Composition of Graphs* (1959) is the classical product reference; replacing individual vertices by independent sets of different sizes is the substitution viewpoint for this search. It gives an exact exclusion when \(k=l\) and \(t=0\): the two hub classes merge into one false-twin class of size \(M=m_1+m_2\ge2\). Counting the \(2k\) cycle edges incident with contacts and the \(Mk\) hub edges gives
   \[
   R=\frac n2-k+\frac{k\sqrt2+M\sqrt k}{\sqrt{M+2}}.
   \]
   The longest cycle gap between consecutive contacts has length \(n-2k+2\), so a hub has eccentricity \(n/2-k+2\). For \(k\ge4\) and \(M\ge2\), already \(M\sqrt{k}/\sqrt{M+2}\ge2\). Thus \(R>\mathrm{ecc}(\mathrm{hub})\ge\mathrm{rad}\) throughout this subfamily, regardless of whether cloning lowered \(R\).

These checks are consistent with the statement, but do not settle arbitrary cyclic caps, other flips, or partially overlapping contact sets.
