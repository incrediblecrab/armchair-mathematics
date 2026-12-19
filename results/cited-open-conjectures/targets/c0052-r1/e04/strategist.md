[
  {
    "idea": "Test whether one final singleton mixes two real-rooted neighboring rows into a nonreal row. Take every permutation α of (2,4,6,8,10), append 1, and test i=3,5,7,9.",
    "why": "The existing evidence favors the conjecture, but the common sign meshes compare different compositions at the same i. A final singleton instead mixes rows at i and i−1 of the same prefix, with weights fixed by tree insertion.",
    "compute": "Write P_j for the requested row of α. Since |α|=30, applying D to xH(x²,y²,z²) gives the final row exactly as R=(2i+1)P_i+2U, where U=(16−i)P_{i−1}+(1−t)P'_{i−1}. Compute all 480 sums by cached prefix insertion. Sturm-count R/gcd(R,R') on the whole line; isolate the roots of P_i and U to test whether they have a common interlacer.",
    "progress_signal": "A Sturm count below the squarefree degree certifies a counterexample; retain (α,1), i, R and the endpoint variations. Lack of a common interlacer alone is not a failure. Conversely, a common interlacer certifies every positive mixture of those two summands, not just R."
  },
  {
    "idea": "Search an entire unbounded family for a collision between sampled multiplicities: α=(2h,3,1,4,2), h≥8, i=h−3. Every target row has degree eight.",
    "why": "Here the only growing block comes first, and the row stays a fixed distance from the largest possible i. This makes the row coefficients polynomial in h: one can decide the whole integer ray rather than extrapolate from a finite sweep.",
    "compute": "Retain only y,z total degree ≤16, which insertion never decreases. For the initial block, put k=a+b. For 1≤k≤8 the coefficient of x^(2h+1−2k)y^(2a)z^(2b) is 2h·binom(2h−k,k−1)·binom(h+a,2a)·binom(h+b,2b)/((h+a)(h+b)), by multivariate Lagrange inversion of X,Y,Z. Its degree in h is at most 3k−2. The suffix adds at most 10 to that degree, since inserting r nodes expands at most r of the old x factors. Thus 33 exact evaluations, h=8,…,40, reconstruct every row coefficient by interpolation. Form the log's reduced quartic Q(s); partition h≥8 by the real zeros of its endpoint coefficients and discriminant, using squarefree factors over Q(h) and retaining exceptional specializations.",
    "progress_signal": "Test one integer in each nonempty open cell and every integer boundary separately. At a suspect h, give the explicit degree-eight row and its squarefree whole-line Sturm deficit. If none fails, the calculation excludes every h≥8 in this family."
  },
  {
    "idea": "Look for a collision of reciprocal pairs near −1 in middle rows of aperiodic blocks. Set p_(j+1)=1+3(popcount(j) mod 2) for 0≤j<2^k, k=5,6,7; test i=floor(n/3), floor(n/2), floor(2n/3), where n=floor(N/2).",
    "why": "The earlier power sums of the reduced roots s emphasize the largest s, hence pairs farthest from −1. Moments of 1/(4+s) emphasize the opposite end. The proposed words also have neither long constant runs nor a repeating two-block period.",
    "compute": "Compute the insertion recurrence modulo (y−z)^17; this truncation is exact because Y−Z=(y−z)/(1+uX). For row P of reciprocal degree d=2m+e, e∈{0,1}, write P=t^m(1+t)^e C(w), w=(t−1)^2/t. The retained expansion at y=z gives C through w^8 since t=(y/z)^2. Real-rootedness requires C(w)/C(0)=∏(1+λ_j w) with 0≤λ_j≤1/4, padding with zeros to m factors. Compute their Newton sums p_0=m through p_8 and test all principal minors of (p_(a+b)) for 0≤a,b≤4 and (p_(a+b+1)/4−p_(a+b+2)) for 0≤a,b≤3.",
    "progress_signal": "A negative minor is an exact obstruction: the second matrix weights each root by λ_j(1/4−λ_j), which cannot be negative under the conjecture. Reconstruct that full row and record its squarefree Sturm deficit. Passing minors are only a partial test, not a root count."
  }
]
