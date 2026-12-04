[
  {
    "idea": "Scan fixed widths inward from Lemma 3.8, using tilted peak crossings to prioritize the same counts.",
    "why": "Highest priority: the smallest directly measured relative gap was near the lemma boundary, and one coefficient table tests many consecutive sizes. The evidence favors Chen, but does not locate the weakest untested gap.",
    "compute": "For h=88,…,104, fix k=h+1 and scan from floor(h²/15)+1 through floor(h²/9); the first path starts at (517,89). In rows 513–1023 also flag crossings between consecutive sizes of aP(n,j+1)−bP(n,j), for a/b in {4,9,129/10}, and inspect centers j−1 through j+2. Throughout, skip centers already settled by the log, including lemma-covered indices, proved family members, and the certified right tails at 1024 and 2048. Reuse overlapping triples. Compute C(n,j)=(n!)²[zⁿ]F_j by the logged recurrence, reconstruct C with CRT product greater than n!, then difference consecutive C values to obtain P.",
    "progress_signal": "Rank by the exact relative gap D/P(n,k)² and record the boundary slack 15n−(k−1)². Test every available triple, not just crossings. Only three actual masses with negative integer D certify failure."
  },
  {
    "idea": "Measure one-step LIS growth across the edge, including both parities of the Charlier turning point.",
    "why": "Low incremental cost once adjacent rows are available. This merges the mode-shoulder, stay-versus-increase, and discriminant proposals without requiring a mode reversal.",
    "compute": "For 512≤n<1024 test unchecked centers in row n+1 with |k−2√n|≤4n^(1/6). Prioritize k=2m−1 at sizes m²−1,m²,m²+1 and k=2m at sizes m(m+1),m(m+1)+1, for 23≤m≤45. Put J_j=(n+1)C(n,j)−C(n+1,j). Appending a final rank raises LIS by at most one, so S_j=(n+1)P(n,j)−J_j counts extensions staying at j and I_j=J_{j−1} counts arrivals. Their sum Q_j is exactly P(n+1,j).",
    "progress_signal": "Compare D_k(Q) with (n+1)²D_k(P_n). The cross term 2S_kI_k−S_{k−1}I_{k+1}−I_{k−1}S_{k+1} measures the effect of mixing the groups; erosion or a discriminant sign change is not a violation."
  },
  {
    "idea": "Use exact Charlier sign changes to select left-edge occupation dips, then test whether they survive conditioning on the maximum.",
    "why": "A single integer recurrence replaces several overlapping zero-crossing and Airy-window searches. It is cheaper to locate an oscillation than to compute joint particle counts.",
    "compute": "Start with n=m², 23≤m≤40, then m²±1 for 23≤m≤32. Generate c₀=1, c₁=n−1, c_r=(n−r)c_{r−1}−(r−1)c_{r−2}. Test widths on both sides of the first two sign changes, counting an exact zero once. Also use n=m⁴, 5≤m≤8, in 2m²−3m≤k≤2m²−m; retain the minimizer of occupation curvature there even if no sign changes. Compute the full one-site count A_j by the logged Bessel coefficient or the Charlier convolution, not just its final squared term.",
    "progress_signal": "With R(x)=x_k²/(x_{k−1}x_{k+1}) and v_j=P(n,j)/A_j, prioritize small R(A), then compare R(A)R(v) with 1 exactly. This distinguishes a dip in occupation from a dip in actual LIS mass."
  },
  {
    "idea": "Find where the two-site right-edge certificate stops proving positivity on n=m⁶+1, starting at n=730.",
    "why": "This extends the successful occupation bound to new rows. Pair counts cost more than one-site counts, so use them to locate the transition rather than computing higher-order inclusion–exclusion everywhere.",
    "compute": "For m=3 first, then larger m, scan 2m³−3m≤j≤2m³+m². Compute the logged integer occupation counts A_j,B_j and set L_j=max(0,A_j−B_j), G_j=L_j²−A_{j−1}A_{j+1}. Discard G_j>0. Reconstruct actual mass triples on the nonpositive side of each sign switch first; if the whole band is inconclusive, start at the minimizer of |G_j|/A_j².",
    "progress_signal": "G_j>0 extends the proved region. G_j≤0 only marks a failure of the bound; compare it with the reconstructed D to measure how much margin the bound lost."
  },
  {
    "idea": "Restore explicit rectangular shape classes that occur only at neighboring widths.",
    "why": "A cheap arithmetic test with a known direction of effect: restoring either neighbor lowers the gap. Its limitation is that the exceptional classes may carry very little weight.",
    "compute": "First take k=14m, n=14m²−1, 7≤m≤12. The lower neighbor has an exceptional weight B=Σ_{τ⊢m−1}(f^((k−1)^m,τ))², computable by hook lengths; neither other width admits m tied longest rows. Also test k=2m+1, n=2m(m+1), 16≤m≤24, where both neighbors admit exact rectangles but the center does not. Use n−1 and n+1 as controls. Compute all unrestricted masses by C-differencing.",
    "progress_signal": "In the first family compare BP(n,k+1) with the gap after removing B; in the second compare the combined restoration loss with the gap after removing both rectangles. A loss larger than the restricted gap gives the exact negative unrestricted D."
  },
  {
    "idea": "Track the crossover from three or more tied longest rows to fewer than three.",
    "why": "Unlike the logged one-versus-many split, the class balance selects the width. This is a more expensive shape-resolved test, so start at n=529.",
    "compute": "For n=m² starting at m=23, let H_j(q) count width-j shapes with at least q longest rows, weighted by (f^λ)². Compute H_j(q) as (n!)²[z^(n+j(j−1)/2)] det(Σ_{x=q}^{n+j−1} x^(a+b)z^x/(x!)²) for 0≤a,b<j. In the transposed shape, x_i=λ′_i+j−i and min x_i≥q is exactly the tie condition. Locate the first j with 2H_j(3)<H_j(1) and test j−1,j. The same determinant resolves q=1,2,3 in the fourth-power windows above.",
    "progress_signal": "Compare the gaps before and after restoring shapes with exactly two and then exactly one longest row. Only the q=1 gap is the conjectured gap, because H_j(1)=P(n,j)."
  },
  {
    "idea": "Hold a second-row cutoff fixed across a triple, using a conditional median when ties alone are rare.",
    "why": "The fixed ceiling gives a correction of known sign; the median variant tests whether a larger class can matter. Both can use restricted tableau determinants instead of large particle-avoidance determinants.",
    "compute": "Start at n=m², 23≤m≤40, k=2m−d with m≤d²≤9m. The ceiling λ₂≤k removes nothing at k−1,k and removes exactly H_{k+1}(2) at k+1. For the median variant use k=52,…,63 at n=1024 and 77,…,90 at n=2048. At width j, the condition j−λ₂>d forces shifted column coordinates 1,…,d+1 to be present. In the preceding determinant with q=1, multiply each summand for those coordinates by u and extract [u^(d+1)]. This gives the exact class weight. Find its half-mass crossing in d and hold d fixed across adjacent widths when the conditional median changes.",
    "progress_signal": "For the ceiling, the restoration loss is exactly P(n,k−1)H_{k+1}(2). For the median split, measure the cross term against the two within-class gaps. Skip already certified centers even if an adjacent median changes."
  },
  {
    "idea": "Use transpose symmetry to split LIS into the larger and smaller of the increasing and decreasing subsequence lengths.",
    "why": "A distinct but lower-priority mixture test: it requires a square-constrained count and has no known small-margin signal. Reuse the unrestricted median-row counts.",
    "compute": "For 513≤n≤640 take the five centers around the least h with 2C(n,h)≥n!. Let S_j be the squared-tableau-weight sum in a j×j square. Compute it with the same moment determinant, now summing x from 0 to 2j−1 to allow padded shapes and enforce the square. By transposition, S_j and 2C(n,j)−S_j count the events max(LIS,LDS)≤j and min(LIS,LDS)≤j, respectively. Their backward differences X,Y satisfy X+Y=2P.",
    "progress_signal": "Compare the mixture cross term with the two within-class gaps. The unrestricted integer gap is exactly D_k(X+Y)/4; a negative component gap alone is irrelevant."
  }
]
