REPORT:

**No counterexample. The swap-extension hypothesis is ruled out for the proposed family.** For every integer \(n,H\ge1\), every \(0\le q,j\le H\) integral, and every \(w\in\mathbb Z^2\), the unmixed hull and the hull with the single added orbit through \((j,w,w)\) have effective \(\varphi[t]\). The exclusion does not assume the faces pass the stabilizer test. It does not settle Corollary 7.10 for other polytopes.

For the requested unmixed seed \((n,H,q)=(1,2,1)\), all **38 required face orbits** pass the whole-stabilizer test: respectively \(16,14,7,1\) in dimensions \(2,3,4,5\). The exact character calculation is below. The raw axial counts at \(B\) and \(U\) coincide, but their numerator traces do not.

| \(i\) | Fixed-point counts \(\chi_{iP}\) at \(E,X,B,S,U\) | Numerator traces \(\varphi_i\) at \(E,X,B,S,U\) | Proposed \(+,-\) multiplicities |
|---:|---|---|---|
| 1 | \(90,33,3,12,3\) | \(84,30,3,10,1\) | \(3,0\) |
| 2 | \(1319,185,5,53,5\) | \(794,89,5,28,1\) | \(39,30\) |
| 3 | \(7921,553,7,151,7\) | \(1337,95,5,37,1\) | \(70,58\) |
| 4 | \(29961,1233,9,327,9\) | \(435,66,3,19,1\) | \(20,14\) |
| 5 | \(86000,2321,11,608,11\) | \(13,7,1,1,1\) | \(0,0\) |

For example, the smaller degree-four multiplicity is
\[
\frac{435-2(66)+3-3(19-1)}{18}=14.
\]
Every genuine mixed enlargement tested at this seed with \(\max(|w_1|,|w_2|,|w_1-w_2|)\le2\) **increased** the smaller multiplicity in each target degree. The respective minima among those enlargements were \(41,81,18\), versus \(30,58,14\) unmixed. All 16 distinct hulls audited directly passed every required face.

**Why the exclusion extends beyond the examples.** The swap count used the actual diagonal lattice \((z,u,u)\). In diagonal coordinates the only possible nonintegral vertices are the three half-spikes. No two share an edge: their midpoint lies in the relative interior of the base triangle at height \(q\). Pulling integral vertices first therefore gives at most one half-integral vertex per tetrahedron. Each half-open tetrahedron contributes a nonnegative numerator against the swap denominator \((1-t)^4(1+t)^2\). Extending that triangulation to an enclosing lattice prism by placing its vertices gives a coefficientwise upper bound on \(S\). The other fixed slices are lattice polytopes, so this also establishes polynomiality without invoking the disputed corollary.

For each target degree, write \(e\le E\), \(x\le X\le\bar X\), and \(0\le S\le\bar S\) for the computed coefficient bounds. The four gaps checked were
\[
e-2\bar X+B-3(\bar S-U),\quad e-2\bar X+B-3U,\quad
e+4x+4B-3\bar S-6U,\quad e+x-2B.
\]
Their nonnegativity certifies **all** irreducible multiplicities, not just the proposed pair.

Writing \(r=\max(|w_1|,|w_2|,|w_1-w_2|)\), symbolic coefficient bounds covered \(n\ge2,\ r\le2n\) using the original prism, and \(r\ge\max(2n,25)\) using a product of two inscribed hexagons in the mixed layer. For \(H\ge2\) this left 4,451 rotation-orbit pairs \((n,w)\). The prism and axial double-cone bounds resolved all but 14, all at \(n=1\).

For those 14, let \(D=\operatorname{conv}((2T,0)\cup(0,2T))\) and \(L=\operatorname{conv}(D\cup(T_w\times T_w))\), where \(T_w=\operatorname{conv}\{R^iw\}\). The lower hull with section \(D\) at the endpoints and \(L\) at \(j\) gives stronger bounds by counting at **every rational breakpoint** of the sections \((m-u)D+uL\). Across the 14 cases, the least certified gaps at \(H=2\) were **\(1158,2088,324\)** in degrees \(2,3,4\); their least slopes in \(H\) were **\(411,1134,267\)**. Thus the gaps stay positive at every larger height. At \(H=1\), the separate width-one calculation left 227 finite pairs, with least certified gaps **\(45,18\)** in degrees \(2,3\); degree four is top or zero.
