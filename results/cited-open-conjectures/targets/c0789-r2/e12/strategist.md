[
  {
    "idea": "At s=15, look for a (121,16,2) biplane among projections of weight-20 words of the extended binary quadratic-residue code QR(128). Do not require the biplane to inherit any code automorphisms.",
    "why": "A signable support needs a self-orthogonal binary incidence code of rank 60. On seven coordinates, restrict QR(128) to words projecting into a [7,3,4] simplex code, then delete those coordinates. Self-orthogonality survives, and a weight-20 word projecting to a simplex tetrad becomes a candidate block of size 16.",
    "compute": "Enumerate sums of at most five rows of a systematic QR(128) generator. Develop up to four distinct weight-20 seed orbits under PSL(2,127). Try H={∞,0,1,2,3,4,5} and H={∞,0,1,2,4,8,16}, with all 30 simplex codes on each H. Deduplicate projected blocks. Reject a pool if any point pair occurs fewer than twice; otherwise solve for a subfamily covering every pair exactly twice, then solve its flag-signing equations over F2.",
    "progress_signal": "An exact twofold cover gives a new biplane candidate, not yet a counterexample. The certificate is the explicit signed matrix W with WWᵀ=16I and |W||W|ᵀ=14I+2J. A failed pool excludes only the tested words and projection."
  },
  {
    "idea": "At s=17, search for an embedded example in the non-Desarguesian Hall plane of order 361, reconstructing it from two antipodal lines.",
    "why": "The embedding exclusion in the paper is Desarguesian. In any ambient projective plane, two antipodal 18-point lines and their matching determine all 306 other selected lines: take every cross-join except the 18 matched joins. Intersections of non-antipodal selected lines are then forced, so no search over subsets of ambient points is needed.",
    "compute": "Set K=F19, F=K(θ) with θ²=−1. Construct the Hall spread by retaining slopes outside K and replacing the K-slopes and vertical direction by uK×uK for u in F*/K*. On y=θx and y=θx+1 take x-coordinates t+θat² and t+θbt³ respectively, with t in K* and a,b in K. Try the 108 matchings t↦ct^e with c in K* and e a unit modulo 18. Label matched endpoints alike. Intersect joins ij and hl whenever i≠h, j≠l and hl≠ji, including intersections at infinity. Reject as soon as a join acquires more than 16 forced off-base points.",
    "progress_signal": "Exactly 272 distinct forced off-base points gives a candidate to verify. Retain its 308×308 incidence matrix A only if all row and column sums are 18 and AAᵀ=17I+J−P for a fixed-point-free involution P. The search covers 38,988 base-set/matching choices."
  },
  {
    "idea": "At s=15, test sharply deranged families invariant under the diagonal action of G=PGL(2,7) on two disjoint copies of its eight-point projective line.",
    "why": "This is an 8+8 action, not the excluded 1+15 action. The useful bound is on oriented permutations: a solution has 210, but |G|=336. Every permutation in an invariant solution therefore commutes with an element of prime order. This makes the whole symmetry class testable without scanning 16! permutations.",
    "compute": "Enumerate centralizers in S16 for representatives of the prime-order subgroup classes. Their generator cycle types are 2^8, 1^4·2^6, 1^4·3^4 and 1^2·7^2, giving fewer than 11.5 million raw permutations altogether. Discard permutations with 1- or 2-cycles. For each survivor unite its G-conjugacy orbit with its inverse orbit; reject immediately if its size exceeds 210 or a noninverse pair fails the one-agreement test. Search the remaining orbit unions for a pairwise compatible collection of total size 210.",
    "progress_signal": "A weight-210 collection gives explicit permutations. Construct A by Proposition 2.13 and verify its dimensions are 242×242, its row and column sums are 16, and AAᵀ=15I+J−P. A certified upper bound below 210 excludes this entire action, not s=15."
  }
]
