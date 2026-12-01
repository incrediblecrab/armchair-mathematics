[
  {
    "id": "H1",
    "idea": "Vary the odd field order q in distributed tightenings of Tr₇(Q₇(q) ⊕ Bₙ), and test whether a discriminant crossing is reachable by an explicit packing.",
    "why": "The q=25 proof excludes every packing at that order. Changing q moves the untightened gamma cubic Gₙ,ᵩ while leaving the correction per tightened basis fixed at a(t)=1+114t+720t²+272t³. A collision matters only if it moves to a feasible positive integer k.",
    "compute": "Recover Gₙ,ᵩ from the seven flag rows n=0,…,6. Form D=discₜ(Gₙ,ᵩ−ka), P=binom(n,6)/7. First test q=3,5,9,27,49,81 by expanding (1+z)⁴D at n=9+v, k=Pz/(1+z); check k=P separately. Where coefficient signs do not settle positivity, isolate the quartic's k-roots by Sturm for n=9,…,160. To realize k, partition the seven-subsets of {0,…,n−1} by their element sum modulo n. No two blocks in one class share six elements, and the largest class has at least ceil(binom(n,7)/n) blocks. Take its first k blocks in lexicographic order if it is large enough.",
    "progress_signal": "A negative D at a realized integer k warrants reporting q, n, the packing, the exact H* independently recovered by Propositions 4.6–4.7, and its square-free Sturm count. Conversely, a strict positivity certificate after also substituting q=3+u would exclude the entire family. The evidence so far favors the conjecture."
  },
  {
    "id": "H2",
    "idea": "Test a rank-six transversal matroid whose three rank-three flats meet at three different points. On six matching slots, give a, b, c elements respective neighborhoods {1,2,3}, {3,4,5}, {5,6,1}, with a,b,c≥3. Add one singleton-neighborhood element at each of slots 1, 3, 5.",
    "why": "Each pair of distinguished flats spans rank five, but all three span only rank six. Thus the third flat contributes differently to flags through a pair than to flags through either flat alone. The target is precise: the paper's rank-six nonmatroid example has gamma vector (4,19,23) and discriminant 19²−4·4·23=−7.",
    "compute": "Compute ranks by maximum matching and flag counts by flat type, then obtain (g₀,g₁,g₂) by Theorem 4.9. A flat contains 0, 1, 2, or all elements of each triple-neighborhood class: once three are present, an additional copy cannot increase matching rank. Consequently a flag distinguishes at most two individual copies per class before saturation. Its multiplicity has degree at most two in each parameter, so the 27 triples in {3,4,5}³ determine each gᵢ exactly throughout the family. Form Δ=g₁²−4g₀g₂ and exploit symmetry by writing a=3+u, b=a+v, c=b+w.",
    "progress_signal": "An integer triple with Δ<0 gives an exact nonreal-root certificate for H*=g₀(1+x)⁵+g₁x(1+x)³+g₂x²(1+x); independently verify its coefficients from the flats. A proof that Δ≥0 on the ordered parameter range would instead settle all multiplicities, not just the interpolation grid."
  },
  {
    "id": "H3",
    "idea": "Search the binary evaluation matroids between first- and second-order Reed–Muller codes on four variables. Take all 16 points y of F₂⁴ as columns and use rows 1, y₁,…,y₄ and a basis of a k-dimensional subspace U of the six square-free quadratic monomials' span, for k=2,3,4.",
    "why": "Quadratics with polar form of rank two can have 12-point zero sets; those of rank four can have 10-point zero sets. Both types can occur in one U. Their intersections change flags below the top rank, and k=4 tests the first gamma quartic in this family rather than extrapolating from cubics.",
    "compute": "Enumerate the 651, 1395, and 651 subspaces for k=2,3,4 in reduced row-echelon form. Reduce to GL(4,2) orbits under variable substitution modulo affine terms, since all affine rows are already present. For each representative, compute binary ranks on the 65,536 column subsets, retain the flats, and compute H* by Propositions 4.6–4.7. Apply Sturm to S=H*/gcd(H*,H*′).",
    "progress_signal": "A real-root count below deg S gives a hit: publish the quadratic basis of U, the exact H* checked by Theorem 4.9, and the Sturm variations. If every representative passes, orbit sizes summing to the three stated totals certify exhaustive coverage of these rank-seven, rank-eight, and rank-nine families."
  }
]
