REPORT:

**Both degree-16 affine-coset systems are infeasible.** Even after dropping every matching-balance equation, exact coverage forces \(3456/5\) selected cosets of one type. This rules out every union of cosets \(e\,\mathrm{AGL}(4,2)\) as the even centers, without assuming any further symmetry. It gives no counterexample and does not rule out an unrestricted tiling of \(S_{16}\).

**Exact certificate.** Label the points \(0,\ldots,15\) by their four-bit vectors, and let \(G=\mathrm{AGL}(4,2)\). Fix the partition \(B_0\) into four consecutive tetrads. Give \(eG\) the type \([B_0^e]\), where brackets denote the \(G\)-orbit of an unordered tetrad partition. There are 34 types. The obstructing type \(*\) is represented by
\[
\big\{\{1,3,4,5\},\ \{0,2,9,10\},\ \{6,7,8,11\},\ \{12,13,14,15\}\big\}.
\]
Its affine orbit has size \(6720\), so the number of cosets of this type **per parity** is \(s_*=6720\cdot24^5/(2|G|)=82{,}944\).

To reproduce the check, form the \(34\times34\) integer matrix \(Q\): for a representative partition of type \(i\), \(Q_{ij}\) counts the 120 point transpositions that send it to type \(j\). Starting with the unit vector \(v\) at type \(*\), successively apply \(Q-cI\) for
\[
c=10,18,20,22,27,28,32,34,35,44,54,68,120.
\]
Exact integer computation returns zero in all 34 entries. Since none of the factors has \(c=0\), the annihilating polynomial has nonzero constant term, so \(v\in\operatorname{im}_{\mathbb Q}Q\).

Now let \(z_i\) count selected even cosets of type \(i\), and \(s_i\) count all odd cosets of that type. Unique coverage requires \(Q^\mathsf Tz=s\); counting all even cosets gives \(Q^\mathsf Ts=120s\), since the type sizes agree across parities. Thus \(z-s/120\) is orthogonal to \(v\), forcing
\[
z_*=\frac{82{,}944}{120}=\frac{3456}{5}\notin\mathbb Z.
\]
The contradiction uses only the relaxed coverage equations, so balance cannot rescue the construction.
