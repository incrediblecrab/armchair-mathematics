{
  "action": "synth",
  "reason": "The six indices used for Chabauty need not be the indices that force p to divide q. Separating those roles lets one certified curve exclude multiple surviving 13-hit patterns at N=57.",
  "hypothesis": {
    "idea": "Find a six-index set T whose curve excludes nonconstant progressions when p divides q, and a set U that forces p to divide q. Then T ∪ U is forbidden even if neither set alone is forbidden.",
    "why": "If p does not divide q, all hit indices modulo p must lie in an affine image of the square residues, including zero. Failure of this finite test on U forces p to divide q. If T has six distinct residues modulo p, removing common square factors then gives p not dividing a, so t=a/q reduces to infinity on y²=∏_{i∈T}(t+i).",
    "compute": "Apply the 24 known cuts first. For actual surviving 13-sets, test odd primes from 7 through 43 by exact affine-residue enumeration and extract inclusion-minimal forcing sets U. Prioritize recurring six-sets T with distinct residues at those primes. Certify Jacobian rank below two and isolation of both infinity points in their residue disks before adding translates and reflections of T ∪ U as cuts. Count newly eliminated survivors after overlap; a surviving index set is not a counterexample without explicit a, q and roots."
  }
}
