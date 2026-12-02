[
  {
    "idea": "The first collision occurs at 18 or 19 vertices, immediately beyond the paper's verified range.",
    "why": "An exhaustive search at these orders tests pairs with unrelated shapes, which a search based on local modifications would miss.",
    "compute": "Stream the 123867 unlabeled trees of order 18 and 317955 of order 19. Define L(z^k)=1/(1-q^k) for k>=1, extended linearly. At each rooted vertex set F_v(z)=z times the product of L(F_u)-F_u(z) over its children u. Then F_v(q^c) counts weighted colorings with v colored c, and S_T=L(F_root) is the stable specialization. Group trees within each order by S_T at q=3 and 9 modulo 998244353.",
    "progress_signal": "Unequal residues prove inequality. For every tie, compare P_T=D_n S_T over the integers, where D_n is the product of 1-q^i for i=1,...,n. Edge inclusion-exclusion gives denominator products over component sizes that divide D_n, so P_T has degree at most n(n-1)/2. Two distinct canonical tree codes and their common numerator vector certify a counterexample; no surviving tie rules out both orders."
  },
  {
    "idea": "Two caterpillars may collide when their spine words have identical interval statistics but are not reversals. Start with 01001101 and 01101001, attaching one leaf at each 0 and two at each 1.",
    "why": "These words have the same multiset of (length, number of ones) over all contiguous intervals. In inclusion-exclusion over spine edges, every term with just one nonsingleton monochromatic block therefore matches a term of the other tree: the block has the same length and leaf count, and the remaining singleton spine vertices have the same types. Only interactions between disjoint blocks can separate the pair.",
    "compute": "Enumerate binary words of lengths 8, 11 and 14 up to reversal and group by that interval multiset. For each nontrivial group, attach a leaves at each 0 and b at each 1 for 1<=a<b<=4, retaining orders 20 through 50. Compare the full stable specializations using the modular screen and exact numerator test above.",
    "progress_signal": "For the seed, record the first differing stable coefficient or the common numerator if none differs. A common numerator for any tested pair certifies a collision: deleting all leaves recovers the spine, so distinct words not related by reversal certify nonisomorphism."
  },
  {
    "idea": "Switch four rooted limbs across a central edge so that the products of the two sides' stable specializations agree.",
    "why": "Let K(A,B) be the stable specialization of a new vertex joined to the roots of limbs A and B. Joining sides AB and CD by an edge gives K(A,B)K(C,D) minus the contribution where the two new vertices have equal color. That subtracted contribution is identical for all three pairings of the limbs. Thus product equality is necessary and sufficient for a switch to preserve the stable specialization.",
    "compute": "Precompute K modulo 998244353 at q=3 and 9 for all pairs of the 85 unlabeled rooted limbs of orders 1 through 7. For each quartet of distinct limbs giving total order 20 through 30 including the two new vertices, compare all three pairing products. This takes at most 2024785 quartets.",
    "progress_signal": "For a tie, check that the assembled trees have distinct unrooted canonical codes. Publish the four rooted limb codes, the two pairings, and the common product after exact multiplication by D_n. The equal-color cancellation makes this an exact certificate for the assembled trees."
  }
]
