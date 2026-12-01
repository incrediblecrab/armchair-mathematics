I know of **no exact counterexample** from the pre-May-2026 literature. The strongest leads I can identify are a rank-sequence formula that independently checks H1’s histogram reduction, an exact orbit-incidence test for H2, and a subspace-lattice inversion that makes H3 feasible without constructing the ground set. These are reductions, not root tests on the proposed candidates. The two-outside-point control supports the conjecture; none of the three hypotheses supplies contrary evidence yet.

### H1 — Rank-three matroids with a long line

A simple rank-three matroid is a finite linear space: every pair lies on exactly one line, and not all points are collinear. Thus the proposed outside-block construction needs **no field-realizability test**. Pairwise-disjointness of the *pairs* covered by the blocks, together with distinct attachment points, suffices. Distinct attachments can change the isomorphism type relative to a realization with shared attachments, but they preserve the line sizes: the number of ordinary lines is forced by the pair count.

**Derksen’s \(\mathcal G\)-invariant (2009)** and **Bonin–Kung’s equivalence with catenary data (2018)** give an independent way to check that line sizes are the right deduplication key. In a random ordering of a simple rank-three matroid, the first two elements increase rank. If \(J\) is the position of the third rank increase and \(h_m\) counts all \(m\)-point lines, then exactly
\[
\Pr(J>j)=\frac{\sum_m h_m\binom mj}{\binom nj}\qquad(2\le j\le n).
\]
Indeed, a rank-two prefix lies on a unique line. Successive differences give the entire rank-word distribution. Duality reverses and complements each rank word, so the histogram determines the dual’s \(\mathcal G\)-invariant as well. Bonin–Kung then gives its maximal-flat-flag data refined by flat sizes. This is a separate route to checking a flag-based calculation, particularly if two attachment patterns appear to give different answers.

**Ferroni–Nasr–Vecchi’s work on stressed-hyperplane relaxation** is the relevant prior construction; I am confident of the attribution but not the publication year. The distinction between triples and larger lines is essential: the complement of a three-point line is a circuit-hyperplane in the dual, whereas the complement of an \(m>3\) line is a circuit of size \(n-m<r\). Thus the Boolean descent correction supplied in the question applies directly to the former, **not** to the latter. At an Eulerian \(\Gamma\)-root the triple correction vanishes exactly. A changed separator sign should therefore be traced to a larger-line correction before spending effort on a Sturm certificate.

### H2 — The three-singular-direction pencil over \(\mathbb F_5\)

**Hirschfeld–Thas, *General Galois Geometries* (1991)** is a source for finite quadrics; **Kramer–Mesner (1976)** is the orbit-incidence method I would adapt. There is an exact point-count check specific to this pencil. Each binary form splits as
\[
u_1^2+u_2^2=(u_1+2u_2)(u_1-2u_2).
\]
A product has \(f(0)=9\) vector representations and \(f(t)=4\) for \(t\ne0\). Consequently the vector fibre over \((a,b)\) has size \(\sum_z f(z)f(a-z)f(b-z)\). Removing the zero vector where appropriate and passing to projective points gives:

| Projective atom | Number of atoms | Points per atom |
|---|---:|---:|
| Base \((0,0)\) | 1 | 246 |
| Nonzero square-class atom with \(a=0\), \(b=0\), or \(a=b\) | 6 | 330 |
| Other nonzero square-class atom | 6 | 280 |

These total \(3906\), the points of \(\mathrm{PG}(5,5)\). There is also a free check on the finer-mask search: in split coordinates multiply the first factor of **each** block by \(2\). This projectivity scales \((Q_1,Q_2)\) by the nonsquare \(2\), so toggles related by a **simultaneous** square-class swap give isomorphic restrictions. It does not justify swapping just one fibre.

For the flat calculation, cache incidences under \(O^+(2,5)^3\), which preserves every atom. If \(c(U)\) counts selected points in an ambient subspace \(U\), then a nonzero \(U\) is spanned by selected points exactly when
\[
c(U)>c(V)\quad\text{for every ambient hyperplane }V<U.
\]
Use **all** such hyperplanes before filtering, not just retained ones: the selected points fail to span \(U\) precisely when some hyperplane contains them all. This gives an exact rank test from the cached incidences, and the retained incidences then give flag counts. I do not know a published dual Chow calculation for these masks. The atom counts validate the partition, not the quadratic discriminant.

### H3 — Elongations of projective geometries

This is a **Higgs lift** (Higgs, 1968), equivalently the matroid union \(N\vee U_{k,E}\), or dually the dual of the \(k\)-fold truncation of \(N^*\). These standard operations specify an explicit matroid for every proposed parameter; no representation of the lift over \(\mathbb F_q\) is required.

**Rota’s subspace-lattice Möbius inversion (1964)** gives a direct check on the proposed spanning-subset recurrence. With \(v_i=(q^i-1)/(q-1)\), the number of spanning \(s\)-subsets of a fixed vector \(j\)-space’s projective points is
\[
T(j,s)=\sum_{i=0}^j {j\brack i}_q
 (-1)^{j-i}q^{\binom{j-i}{2}}\binom{v_i}{s}.
\]
A disjoint counting convention prevents a boundary error: put **every original projective flat** in the projective class. Inside a fixed \(j\)-space, the remaining lift flats of size \(s\) and original rank \(i\), for \(s-i<k\), then number
\[
{j\brack i}_q\bigl(T(i,s)-\mathbf1_{s=v_i}\bigr).
\]
Their lower intervals are Boolean. For an original projective flat, its lower interval is the flat lattice of the same elongation construction restricted to that projective flat. This supplies the two interval types needed for a dimension recursion.

The useful boundary control is **\(q=k+1\)**: a full line has nullity \(q-1=k\), so it is still independent in the lift and is counted once as an original flat. It first becomes dependent for \(q>k+1\). For fixed \(d,k\), the bounded-\(s\) counts above are rational-coefficient polynomials in \(q\); keeping full projective flats separate avoids a variable-size subset enumeration. This makes H3 the strongest prospect for an **infinite-family exclusion**: if rational cuts separate the computed \(\Gamma\)-roots, their sign inequalities can themselves be certified as univariate polynomial inequalities in \(q\). Without those signs or an actual square-free Sturm deficit, I would report neither an exclusion nor a counterexample.
