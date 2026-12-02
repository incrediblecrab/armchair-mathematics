**I don’t know a pre-paper counterexample.** There is an exact benchmark one element short: take \(A=\{x\in\mathbb Z_{512}:x\bmod 8\in S\}\), where \(S=\{1,3,4,5,7\}\). In \(\mathbb Z_8\), the link \(H_4\) consists of the odds, and \(H_x=\{4,4-x\}\) for each odd \(x\in S\). Each link is sum-free, including for repeated summands, so the ordered count is \(C(S)=0\). Every ordered generator triple modulo 8 has exactly \(64^3\) lifts, giving \(|A|=320\) and \(C(A)=64^3 C(S)=0\). Thus the bound would be sharp, but this does not establish it.

Three classical techniques give specific tests for the proposed families:

1. **Alternating runs: use Schur triples in the links.** The classical sum-free-set viewpoint, as in the work of Diananda and Yap, applies to each \(H_x\), not to \(A\) itself. Once the odd set \(O\) is fixed, compute \(K_e=O\cap(O-e)\) for each candidate even \(e\). For every \(f\in(K_e+K_e)\cup(K_e-K_e)\), forbid selecting all of \(e,f,e+f\). Indeed, selecting them puts \(f\) and all of \(K_e\) in \(H_e\); either representation of \(f\) then gives a Schur triple in that link. These clauses depend only on the odd mask and require neither negation nor antipodal symmetry.

2. **Ternary palettes: try fractional cube packings when disjoint packing stalls.** The mod-3 model has an elementary zero-sum certificate: three nonzero residues either include an opposite pair or are all equal. There is no quotient map from \(\mathbb Z_{512}\) onto \(\mathbb Z_3\), so that certificate does not transfer. For a palette with deletion budget \(D\), classical packing–covering duality gives an exact alternative: assign nonnegative integer weights to cubes so each residue has total incident weight at most \(q\), but total cube weight exceeds \(qD\). Then \(D\) deletions cannot hit every cube. Disjoint packing is the case \(q=1\). Include the small edges \(\{t,2t,3t\}\) from repeated generators, counting each distinct vertex only once per edge.

3. **Periodic evens: Kneser’s addition theorem strengthens the fiber test.** Let \(F_r\) be the actual odd-index fiber of size \(n_r\). For a selected quotient triple \(u,v,u+v\), the sumsets \(F_r+F_{r+u+v}\) and \(F_{r+u}+F_{r+v}\) must be disjoint: an equality supplies the four odd vertices of a cube, and its three even vertices are selected by periodicity. Both sumsets lie in the same eight-element coset. For nonempty fibers of sizes \(a,b\), Kneser gives the lower bound \(m(a,b)=\min_{d\mid 8}d(\lceil a/d\rceil+\lceil b/d\rceil-1)\). Hence, whenever all four fibers are nonempty, require
   \[
   m(n_r,n_{r+u+v})+m(n_{r+u},n_{r+v})\le 8.
   \]
   For example, opposite-pair sizes \((4,4)\) and \((5,1)\) pass the proposed pair-total test in both directions, but their sumsets need at least \(4+5=9\) places. This rejects the profile before any eight-bit masks are chosen.

These are pruning rules and certificates for individual families. I have no enumeration counts or certified 321-element set from memory.
