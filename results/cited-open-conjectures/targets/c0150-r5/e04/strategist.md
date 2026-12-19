[
  {
    "idea": "Compare trees with the same perfect-matching quotient. Replace each vertex of a tree B by a pair joined by an edge, and assign each incident edge of B to either endpoint of its pair.",
    "why": "Every resulting tree has the same contribution from all edge subsets whose components have even order: exactly (−1)^m S_B(q²), where m=|V(B)|. Such a subset must retain every pair edge, since deleting one splits the tree into two odd sides. Contracting the retained pairs gives the formula. Only forests with odd components can distinguish two assignments.",
    "compute": "Enumerate all quotients B of orders 11 and 12. Fix one incident edge at each vertex to its first endpoint, leaving 2^(m−2) assignments per quotient and fewer than 685000 total. Deduplicate by unrooted canonical tree code. For this and the next two searches, screen S_T at q=3 and 9 modulo 998244353 with invertible denominators. Certify any survivor by giving both edge lists, distinct canonical codes, and the common integer polynomial D_n S_T, where D_n=∏_{j=1}^n(1−q^j).",
    "progress_signal": "Within each quotient, compare the number of canonical codes with the number of distinct residue pairs. Equal counts exclude every inequivalent assignment for that quotient; a deficit identifies the exact pair to certify."
  },
  {
    "idea": "Use equal power sums to place pendant leaves in different branches. Start with a root adjacent to b hubs, each with s tips. At hub i, attach one extra leaf to each of a_i distinct tips. An explicit 71-vertex test is b=4, s=11, with tuples (0,4,7,11) and (1,2,9,10).",
    "why": "In edge inclusion–exclusion, group terms by the number j of extra leaf edges retained. For any fixed distribution of those j edges among hubs, up to hub permutation, the number of choices is a symmetric polynomial of degree at most j in the a_i. Thus matching the first three power sums makes the entire j=0,1,2,3 contributions identical before specialization. The seed has common sums 22, 186, and 1738.",
    "compute": "For 4≤b≤6 and 4≤s≤12, enumerate sorted tuples with 0≤a_i≤s. Bucket by (b,s,Σa_i,Σa_i²,Σa_i³) and test every nonsingleton bucket with the rooted recurrence, caching the branch with a two-edge arms and s−a one-edge arms for each (s,a).",
    "progress_signal": "The seed gives a check that the search reaches genuinely different configurations: there are 366 versus 336 ways to retain four extra edges all at one hub. That difference is not a series mismatch; the test is whether it cancels against the other configurations in the full stable sum."
  },
  {
    "idea": "Search for a small-core chromatic symmetric function difference that vanishes on the effective color weights of a rooted tree R. Replace every vertex of a core B by a copy of R and connect the roots along the edges of B.",
    "why": "If F_R(q^c) is the coloring sum conditional on root color c, the expanded tree has stable sum X_B(Y) with Y_c=F_R(q^c). Its power sums are M_j=L(F_R(z)^j). Two cores known to differ on the geometric alphabet can therefore still collide if their difference vanishes at these new moments.",
    "compute": "Take every unlabeled core on 6–10 vertices and every rooted nonstar tree on 5–8 vertices having a branching vertex. For each R, cache M_1 through M_10. Evaluate each core by summing (−1)^|A|∏_C M_|C| over its at most 512 edge subsets. Compare cores of equal order for the same R; the expanded orders are 30–80.",
    "progress_signal": "A residue tie identifies a specific module R and two small cores. Substitute the exact rational M_j into their power-sum difference: a zero numerator certifies equality on the expanded trees, while a nonzero numerator rejects the pair without enumerating colorings of either expansion."
  }
]
