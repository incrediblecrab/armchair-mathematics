[
  {
    "idea": "Reduce the punctured two-graph CRT family to a finite search at n=15. For n=5m, take the ten fibres ((r,a_j(r)),(t,j)) in C₅² × C_m², with j=0,1, r∈C₅ and t∈C_m. Require Σ_r a₀(r)≠0 and delete t=0 from fibre (1,0).",
    "why": "Only m=3 needs searching. The first graph X is not collinear, so in affine coordinates it contains 0,e₁,e₂ and a fourth point (s,t). Seven terms from the first three points attain every residue except (4,4); the fourth reaches (4,4) too, since 1+(4−s)+(4−t)≤7. Thus mX=C₅² for m≥7, with repetition allowed. One can then replace m points of row 0 by an intact row-1 fibre, choosing the removed labels to cancel the total. The fibre counts lift exactly. This covers every other admissible m.",
    "compute": "At m=3, for q=1,2,3,4 tabulate the C₅² sums reachable with 15−3q labels from row 0 and 3q from row 1, respecting fibre capacities. Counts lift by choosing t-values in opposite pairs, adding 0 for odd counts, then translating all t-values to avoid the puncture. Cache each row table by its graph. Subtracting the same affine function from both graphs normalizes a₀(0)=a₀(1)=0, leaving at most 5⁸ graph pairs.",
    "progress_signal": "An explicit graph pair with disjoint row-0 and negated row-1 tables for all four q is a certificate. If every pair has an intersection, the entire family is excluded, not just n=15."
  },
  {
    "idea": "Search odd composite n using n−1 inverse pairs ±P and one unpaired point z. Start with three horizontal progressions of lengths m,m,m−1 at n=3m, then vary directions. The three tilted segments with one mate deleted fit the same test by taking the surviving mate as z.",
    "why": "One computation tests every z for a fixed core. This family has a demonstrated obstruction: representatives all at height 1 admit no odd signing of sum zero, since its height is odd and has absolute value less than n. The question is whether any admissible z preserves that obstruction.",
    "compute": "Initialize E={0}, O=∅. For each representative x update simultaneously E′=E∪(O+x)∪(O−x), O′=O∪(E+x)∪(E−x). These are exact even- and odd-support signing sums. If 0∉O, scan z outside ±P for −z∉E. This costs O(n³) Boolean operations per core. For large progression parameters, compress each sign's count k and index sum t using binom(k,2)≤t≤binom(k,2)+k(L−k); opposite choices at a shared index cancel without changing parity.",
    "progress_signal": "Publish P,z and the two nonmembership results. They are sufficient: stripping whole inverse pairs from an n-point witness gives a forbidden signing, and any such signing can be padded to n with unused pairs."
  },
  {
    "idea": "Merge the six-, seven- and eight-packet corner lifts at odd n=3m. Use up to two strings B_i+jD_i over each corner of {0,1}² modulo 3, with D_i=3(1,s_c), disjoint fibres at repeated corners, 0≤j<L_i≤m and ΣL_i=6m−1.",
    "why": "Three full packets cannot work, since three binary corners sum to zero modulo 3 only when identical. The cheapest starting case is five full horizontal fibres and one punctured fibre. Next try truncated horizontal strings, then distinct slopes congruent modulo a divisor of m, which retain a vertical congruence obstruction.",
    "compute": "In the six-horizontal case, branch on which of the five intact fibres has 0<k_j<m. Test the count bounds, Σk_i=3m, Σk_i B_ix=0 mod 3 and Σk_i B_iy=0 mod 3m. A partial intact fibre supplies every horizontal correction in 3C_n. For general strings additionally use integer index sums binom(k_i,2)≤t_i≤binom(k_i,2)+k_i(L_i−k_i) and require Σ(k_iB_i+t_iD_i)=0 mod n in both coordinates. These intervals have no gaps.",
    "progress_signal": "Five infeasible linear systems certify a six-horizontal tuple; one infeasible fixed-dimensional convex integer system certifies a general tuple. Failure of whole-packet selections alone does not count."
  },
  {
    "idea": "Search five parity fibres at even n=2m: take (a_i+2j,h_i), 0≤j<L_i≤m, with distinct (a_i mod 2,h_i) and ΣL_i=4m+1. Include the prescribed-height-order pq slice. As a second pass use the six-fibre n=4t split with lengths (2t,2t,t,t,t,t+1).",
    "why": "Five is the minimum possible number of fibres. Start with lengths (m,m,m,m,1) and distinct (a_i,h_i) modulo 2 on the four full fibres: this rules out every witness made of two full fibres. Both the five- and six-fibre searches have cheap exact tests for mixed selections.",
    "compute": "For counts in bounds require Σk_i=n and Σh_i k_i=0 mod n. Put P=Σa_i k_i, B=Σbinom(k_i,2), W=Σk_i(L_i−k_i). A profile works exactly when P is even and the least residue of −P/2−B modulo m is ≤W. With five lengths sorted decreasingly, an occupancy at least four from either endpoint in any of the first four fibres makes W≥m−1. Test those four linear cases first; otherwise at most 8⁴ profiles remain, since length fixes k₅. The six-fibre split has at most 8⁶ fringe profiles.",
    "progress_signal": "Record an explicit tuple with no feasible interior case and no successful fringe profile. Projected height sums or integral cross numbers alone are not certificates."
  },
  {
    "idea": "Test punctured double graphs at odd composite n=2h+1. Use four runs with (base, step, length) equal to ((0,0),(1,0),h), ((0,u₀),(1,t₀),h), ((h,b),(1,s),h+1) and ((h,b+u₁),(1,s+t₁),h).",
    "why": "Choose a proper divisor d dividing each u_i,t_i, with paired heights distinct and (h+1)b+s·h(h+1)/2 nonzero modulo d. This blocks every one-per-column selection. At n=3d, b=1, s=0, any witness must double at least (d−1)/2 columns, a stronger filter than merely obstructing whole packets.",
    "compute": "For a run (a,v,c), selecting k points contributes ka+qv with every integer q from binom(k,2) through binom(k,2)+k(c−k). Require Σk=n and total contribution zero modulo n. When 4≤k≤c−4 the interval covers every residue modulo n; otherwise fix k to an endpoint value within three. This gives at most 9⁴ fixed-dimensional linear branches per tuple.",
    "progress_signal": "All branches infeasible for specified run parameters certifies the 2n−1 point graph. A lower bound on doubled columns does not."
  },
  {
    "idea": "Test eight full divisor-height packets at n=4m. Over each corner (a,b)∈{0,1}² choose two distinct divisors h of n congruent to b modulo 4, take (a+4j,h) for j∈C_m, and add (u,h*) with u=2 or 3 and h* dividing n. Start at n=20.",
    "why": "Four full packets cannot sum to zero: both corner-coordinate totals would have to vanish modulo 4, forcing four identical corners. This family is narrower than the parity-fibre search but needs only 16 linear feasibility tests per tuple.",
    "compute": "Branch on use ε of the extra point and on a partial packet j. Impose 0≤k_i≤m, 0<k_j<m, Σk_i+ε=n, Σh_i k_i+εh*=0 mod n, and Σa_i k_i+εu=0 mod 4. The partial packet realizes every horizontal correction divisible by 4, so these conditions are exact.",
    "progress_signal": "An explicit divisor and extra-point tuple with all 16 systems infeasible certifies a 2n+1 point counterexample."
  },
  {
    "idea": "Test reflected four-packet lifts at n=4m. For j=0,1,2,3 take g_j=(j,4a_j), d_j=(4,8b_j), the packets g_j+C_m d_j and their reflections about c=(0,1) via x↦c−x, then add w=(u,2+4v).",
    "why": "Both n/2 complete reflected pairs and four whole packets fail. Varying slopes preserves those two obstructions, but the mixed-selection test costs more than for horizontal fibres.",
    "compute": "Write each packet as h+tD, using its actual signed direction D. Branch on empty, full or partial occupancy k. Its index sum r modulo m is respectively 0, binom(m,2), or arbitrary in C_m. For ε=0,1 test Σk+ε=n and Σ(kh+rD)+εw=0 mod n. This gives at most 2·3⁸ fixed-dimensional linear systems.",
    "progress_signal": "All branches infeasible for explicit a_j,b_j,w is the certificate. The branches must allow both members of a reflected pair to be selected."
  },
  {
    "idea": "Deform two full rows into zero-sum quadruples at n=2m, m odd. In CRT coordinates F₂² × C_m², use two runs of lengths (m−1)/2 and (m+1)/2, each with bins (v,a_sv+j b_sv) for v∈F₂². Require Σ_v a_sv=Σ_v b_sv=0, directions of order m, disjoint bins, and one extra point.",
    "why": "This retains an extremal two-row core as a starting parameter. Whole quadruples, even with the extra point, have the wrong length modulo 4. Rank it last because the many independently variable directions make the parameter search larger and the obstruction says little about partial quadruples.",
    "compute": "For each length-L bin use occupancy k and index sum binom(k,2)≤t≤binom(k,2)+k(L−k). Test total length 2m, label sum zero in F₂² and Σ(k a_sv+t b_sv) zero in C_m², including the extra point's contributions when selected. The bins are disjoint, so their choices are independent and the interval test is exact.",
    "progress_signal": "Infeasibility both with and without the extra point, for specified disjoint bins, certifies the counterexample. None of the supplied proposals reports such a certificate."
  }
]
