[
  {
    "idea": "In A4, a failure may run along the flipped coordinate rather than within a fixed mutation layer.",
    "why": "Write M = Σ_m z^m f_m and zy = E. At fixed exponents β of the unchanged variables, the new y-slice is a_q = [x^β](E^(−q) f_(−q)). Its three consecutive coefficients come from three different old layers. The logged division test checked inequalities within layers, not this comparison across them.",
    "compute": "Enumerate all 42 heptagon triangulations, reducing only the test seed by dihedral symmetry. For each representative, expand every distinct compatible product of total degree at most 6 by Ptolemy, omitting seed factors because they only translate slices. Group by the three fixed exponents in each of the four directions. Check both support gaps and C² < LR, including triples straddling exponent zero.",
    "progress_signal": "For a hit, retain the seed, factors, direction, fixed exponents, and exact failing triple or positive–zero–positive indices. Recompute those entries from the neighboring seed using the layer formula. A clean run settles the entire A4 degree-six range, not just the previously sampled layers."
  },
  {
    "idea": "Test three compatible diagonals whose crossing sets overlap pairwise but have no seed diagonal common to all three.",
    "why": "In the nonagon seed T = (p02,p35,p68,p03,p36,p06), the factors p14,p47,p17 cross respectively {p03,p36}, {p36,p06}, and {p06,p03} among the central triangle's sides. Three intervals in a path cannot have this overlap pattern. Fixing the central exponents therefore couples three factors in a way the zigzag pair test could not realize.",
    "compute": "Expand p14 by Ptolemy and rotate vertex labels by 3 modulo 9 to get the other two expansions. Test p14^a p47^b p17^c for positive a,b,c with a+b+c ≤ 7, up to cyclic rotation. Scan all six directions with absent coefficients set to zero. For any hit, also test the three controls obtained by dropping one factor species.",
    "progress_signal": "A negative C²−LR or an internal zero with positive endpoints gives an exact witness once the powers and fixed exponents are recorded. Passing controls would isolate a genuinely three-factor obstruction; a failing control would give a smaller witness."
  },
  {
    "idea": "Use a high binomial power to reweight a short mixed slice, rather than looking for near-equality in a long binomial row.",
    "why": "In the decagon seed x = (p19,p29,p28,p38,p37,p47,p46), Ptolemy gives V = p27 = (1+x3 x5)/x4. In V^D Q, different terms of Q can contribute to one slice with different binomial weights. Their relative weights can be tested at arbitrarily large multiplicity without expanding V^D.",
    "compute": "Enumerate compatible Q of degree at most 4 using nonseed diagonals on both sides of V, which cuts the decagon into two hexagons. Set d = e3+e5. For j = 2,4,6, take one b from each class of supp(Q) modulo Z e_j + Z d and compute c(q,s) = [x^(b+q e_j−s d)]Q by Ptolemy. Test the short sequences A_q(r) = Σ_s r^s c(q,s) at the exact rational weights r = 1/4, 1/2, 1, 2, 4.",
    "progress_signal": "A strict A_q(r)² < A_(q−1)(r) A_(q+1)(r) predicts a finite witness: double D with h = floor(D/(1+r)). The exact coefficient at b−D e4+h d+q e_j is Σ_s binom(D,h+s)c(q,s), and dividing by binom(D,h) gives the tested limit. Report only a finite D, the fixed exponents, and the three violating integers—not the limit itself."
  }
]
