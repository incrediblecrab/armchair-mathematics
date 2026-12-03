REPORT:

No maximal parabolic of \(^{2}E_6(2)\) gives a counterexample. The smallest derangement proportion occurs on the cosets of the parabolic obtained by deleting node \(2\):
\[
\delta=\frac{268812769}{509233725}
      =\frac{89}{325}+\frac{129361072}{509233725}.
\]
All four proportions exceed \(1/2\). This rules out the tested hypothesis, not counterexamples in other actions.

| Parabolic | Deleted nodes | Degree | Unmarked cover orbits | Exact \(\delta\) |
|---|---|---:|---:|---:|
| \(A\) | \(1,6\) | 23,108,085 | 34 | \(29541038/53918865\) |
| \(B\) | \(3,5\) | 3,535,537,005 | 40 | \(1032029582/1527701175\) |
| \(C\) | \(2\) | 3,968,055 | 37 | \(268812769/509233725\) |
| \(D\) | \(4\) | 1,178,512,335 | 44 | \(1032029582/1527701175\) |

**Orbit certificate.** Each entry below is *multiplicity* \(\times\) *centralizer order* \(c\) in the simply connected cover \(\widetilde G\). The left column names exactly the actions in which those orbits are unmarked. Centralizer order alone identifies the indicated sets of orbits except at \(c=63\).

| Unmarked in | Multiplicity \(\times\,c\) |
|---|---|
| \(A,B,C,D\) | \(3\times39,\ 6\times57,\ 6\times99\) |
| \(A,B\) | \(3\times3528\) |
| \(C,D\) | \(3\times423360,\ 1\times63\) |
| \(A,B,D\) | \(1\times162,\ 6\times198\) |
| \(B,D\) | \(3\times972\) |
| \(B,C,D\) | \(3\times2700,\ 6\times51\) |
| \(A,B,C\) | \(3\times63\) |
| \(A,C,D\) | \(6\times105\) |
| None | \(3\times|\widetilde G|,\ 1\times10077696,\ 1\times1567641600,\ 3\times82771476480,\ 3\times302400,\ 3\times270\) |

Here \(|\widetilde G|=229597439051324561817600\). Of the four \(c=63\) orbits, the one unmarked in \(C,D\) has closed fundamental alcove representative \((14,19,26,37,26,14)/21\) in simple-coroot coordinates. The other three are unmarked in \(A,B,C\). The numbering is \(1-3-4-5-6\), with \(2\) attached to \(4\).

**Reconstruction and mass check.** With \(\sigma=(1\,6)(3\,5)\), I enumerated \(\ker(2w\sigma-I)\) on \((\mathbb Q/\mathbb Z)^6\) for the 25 Weyl conjugacy types in \(W\sigma\). Reduction to the closed alcove gave 64 parent orbits. Restricting \(w\) to each Levi Weyl group marked exactly the parent orbits meeting that rational Levi. For each representative \(s\), I computed
\[
c=2^{|R_s^+|}\,|\det(2m-I)|\sum_{v\in W_s^m}2^{\ell_s(v)},
\]
where \(R_s^+\) consists of the positive roots vanishing on \(s\), \(m\in W\sigma\) satisfies \(2ms=s\) and preserves \(R_s^+\), and \(\ell_s\) is Coxeter length in the centralizer Weyl group \(W_s\).

An element \(su\) fixes a parabolic coset exactly when \(s\) is marked: once \(s\) is in the Levi, its centralizer meets the parabolic in a subgroup containing a Sylow \(2\)-subgroup of the finite centralizer, so the commuting unipotent part \(u\) can be conjugated in as well. Each orbit therefore contributes its full mass \(c_2^2/c\) or zero to \(\delta\). These masses summed to **exactly \(1\)** over all 64 orbits; summing only the unmarked rows gives the four fractions above. The center lies in every parabolic, so the proportions are unchanged in the simple quotient.
