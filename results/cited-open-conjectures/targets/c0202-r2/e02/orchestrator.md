{
  "action": "deepen",
  "reason": "Search for a necklace that occurs before every later neighbor of a primitive predecessor. This is equivalent to a failure in \(Q_n\), but the search need not guess the true successor or bound the rank gap.",
  "hypothesis": {
    "idea": "There exist nonconstant first-occurrence words x,y with x primitive and ranks r<s such that none of the n one-bit flips of x has canonical rank in (r,s].",
    "why": "Every necklace adjacent to ⟨x⟩ contains a one-bit flip of x: rotate any distance-one witness to align its first word with x. The true successor has rank at most s, so the empty-neighbor interval forces nonadjacency. Conversely, any primitive counterexample supplies such a y by taking its true successor.",
    "compute": "Encode x,y as SAT bit vectors, starting at n=38,39,41. Enforce canonicality by prefix-parity rank comparisons against all rotations. For each flip u, require either some rotation of u to have rank ≤r or every rotation to have rank >s; this tests the interval condition exactly without enumerating its ranks. Check the encoding first at n=9 with primitivity disabled, using the known pair 113,146. For any primitive hit, find the least canonical rank in (r,s], certify that no intervening rank is canonical, and report both endpoint words and their minimum rotational Hamming distance. Count solver timeouts as unresolved."
  }
}
