[
  {
    "idea": "At s=15, search for a signed biplane whose residual blocks are four affine quadrilaterals on F₂⁴.",
    "why": "This is the first order left open by the paper. Fixing one biplane point labels the other 120 points by the edges of K₁₆: the 16 blocks through the fixed point are the vertex stars, and each remaining block must meet every star twice. Four disjoint 4-cycles give such a block without assuming the biplane is cyclic.",
    "compute": "Identify the 16 labels with F₁₆. Enumerate partitions into four affine F₂-planes and the 3⁴ choices of an undirected 4-cycle on each plane. Group the resulting edge sets under multiplication by F₁₆*. Discard any orbit containing two blocks that do not share exactly two edges. Search for compatible orbits totaling 105 blocks. Adjoin the 16 stars, each augmented by the fixed point, and solve Lemma 2.7's four-flag equations over F₂.",
    "progress_signal": "A 105-block selection gives an explicit biplane, not yet a counterexample. The certificate is its signed 121×121 matrix W with WWᵀ=16I and |W||W|ᵀ=14I+2J, both checked over the integers."
  },
  {
    "idea": "At s=17, complete an eleven-mark ruler to a relative difference set in a nonabelian group of order 308.",
    "why": "For a group with a cyclic subgroup of index two, an 18-mark solution must split 11+7 between the cosets: the 154 differences outside the subgroup require 2·11·7=154. This gives a small exact completion problem not covered by cyclic nonexistence.",
    "compute": "Use G=⟨a,b | a¹⁵⁴=1, b²=a⁷⁷, bab⁻¹=aʳ⟩ for r=43 and 111. In ⟨a⟩ use exponents {0,1,4,13,28,33,47,54,64,70,72}, then try every one-mark replacement retaining 110 distinct nonidentity ordered differences and avoiding a⁷⁷. For each odd-coset candidate aⁱb, tabulate its 22 ordered differences against the core. Exact-cover the odd coset with seven such lists, rejecting repeated or forbidden differences among the seven new marks.",
    "progress_signal": "Return the 18 elements D and the histogram of xy⁻¹ for distinct x,y in D. Multiplicity one on all 306 elements outside {1,a⁷⁷} and zero on those two is the certificate: the left translates of D are the lines."
  },
  {
    "idea": "At s=17, search for a sharply deranged family obtained by deleting two symbols from Möbius permutations on the projective line over F₁₉.",
    "why": "Distinct Möbius maps agree at most twice before deletion. Deleting 0 and ∞ from their cycles changes agreements only where a deleted symbol is bypassed, preserves inversion, and leaves 18 symbols. The entire candidate pool comes from just 6,840 maps.",
    "compute": "Enumerate PGL(2,19), delete 0 and ∞ in cycle notation, deduplicate, and discard permutations with a 1- or 2-cycle. Form inverse pairs and take their conjugation orbits under x↦4x, of order nine. Seed with the inverse pair of x↦2x. Search for 15 nine-pair orbits compatible with the seed and each other, checking that every two permutations from distinct inverse pairs agree at exactly one symbol, including within each orbit.",
    "progress_signal": "The seed plus 15 orbits gives 136 inverse pairs. Output all 272 permutations and independently verify the cycle, inversion, and agreement conditions of Proposition 2.13. An exhaustive miss excludes only this contracted Möbius family; it does not settle Payne's conjecture."
  }
]
