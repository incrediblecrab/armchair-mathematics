[
  {
    "idea": "Look for a failure of the stronger first-occurrence claim at a BRGC reflection midpoint for n = 41, 43, or 47. The reported checks at those lengths establish necklace adjacency, not that the first-occurrence words themselves differ in one bit.",
    "why": "Let c = (2m+1)2^k. If the nearest first-occurrence ranks in its two half-blocks are a = c-1-i and b = c+j, then g(a) and g(b) differ in one bit exactly when i = j: g(a) XOR g(b) = g(a XOR b), and a XOR b must equal 2^(k+1)-1. Unequal skip lengths are therefore an exact target.",
    "compute": "For k = 6, 9, 12, sample 512 blocks per length and k containing ranks of canonicalized pseudorandom words. Scan outward from each midpoint, testing t by comparing it with the prefix-parity ranks of all rotations of g(t). Use only blocks with a nonconstant first occurrence in both halves.",
    "progress_signal": "For unequal offsets, output a, b, both words, and a lower-rank rotation for every intervening rank. Also report the minimum Hamming distance over relative rotations: if it is one, the pair refutes only the stronger claim. Count occupied cuts with nonzero offsets so a negative run distinguishes genuine gaps from ordinary BRGC steps."
  },
  {
    "idea": "Test whether breaking the periodicity of a known composite exception preserves its nonadjacent successor at prime length 53, 59, or 61.",
    "why": "A periodic predecessor has several tied minimizing rotations. Inserting or deleting one or two bits breaks the tie and removes the prime-power exception, but may leave another necklace earlier than every one-bit neighbor.",
    "compute": "Enumerate the actual nonadjacent pairs at n = 9 and 15 and extract each predecessor's shortest root u. For every q with 1 <= |q·len(u)-n| <= 2, insert or delete that many consecutive bits in u^q at every cyclic position, trying all inserted strings and optionally one further bit flip. Deduplicate the resulting prime-length necklaces by C(w), the minimum rank of a rotation. For each pool word x, compare the next larger pool rank with the ranks C(x XOR e_i) of all nonconstant one-flip neighbors.",
    "progress_signal": "An explicit pool word z with C(x) < C(z) and no neighbor rank in (C(x), C(z)] certifies that the true successor of x is nonadjacent, even if z is not that successor. The certificate is x, z, and the n flip results; it does not assume the pool is exhaustive. To name the successor, minimize t in that interval subject to C(g(t)) = t."
  },
  {
    "idea": "Search the entire dense end of D_53 where three even runs of ones can compete to determine the first occurrence.",
    "why": "Write the numbers of ones between cyclically consecutive zeros as gaps, allowing zero-length gaps. At odd length there are an odd number of even gaps. A shortest even gap gives a minimizing start: compared with 01^(n-1), an even gap makes the first prefix-parity disagreement downward, and an odd gap makes it upward. Thus requiring all even gaps to be at least 10 selects a contiguous suffix, not a sample that might omit intervening necklaces.",
    "compute": "Enumerate cyclic gap lists with sum(gap+1) = 53, all even gaps at least 10, and unrestricted odd gaps. There can be only one or three even gaps. Canonicalize, deduplicate, and sort both types together by exact first-occurrence rank; check consecutive pairs, including transitions between types.",
    "progress_signal": "The suffix must contain exactly 2,097,152 one-even-gap necklaces and 22,528 three-even-gap necklaces. Matching those counts makes a negative scan evidence for the entire suffix. For a hit, report both consecutive words and ranks, their ordinary Hamming distance, and the minimum over all 53 relative rotations."
  }
]
