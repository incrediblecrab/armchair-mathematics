{
  "action": "deepen",
  "reason": "A base family need not beat the star itself. If it has sufficiently few incompatible neighbors, it gives a strict counterexample in a cyclic group of twice the order. The exact test reuses the existing weighted masks.",
  "hypothesis": {
    "idea": "Find a nonempty pairwise compatible family I in Z/n for which (2^b−1)|I|>|N(I)|, where b=|B| and N(I) consists of all subsets incompatible with at least one member of I.",
    "why": "In Z/(2n), take B′=2B and identify the even and odd fibers with Z/n. Accept a set if its even fiber lies in I, or if its even fiber lies outside I∪N(I) and its odd fiber contains B. A pair involving the first branch has a witness in the even fiber; two second-branch sets have one in the odd fiber. The exact surplus over the star is 2^(n−b)((2^b−1)|I|−|N(I)|).",
    "compute": "Prioritize affine-inequivalent bases without a known simultaneous-basis certificate. Group every subset S by M(S)={t:B+t⊆S}, retaining multiplicities, including the empty mask. Select pairwise intersecting nonempty masks for I; charge each mask disjoint from any selected mask once, at its full multiplicity, to N(I). Maximize the integer surplus criterion. For a positive optimum, save n, B and the selected masks, then independently enumerate all base subsets to certify both counts and pairwise compatibility."
  }
}
