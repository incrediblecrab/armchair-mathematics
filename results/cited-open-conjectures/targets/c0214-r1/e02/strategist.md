[
  {
    "idea": "Test a rectangle with one extra diagonal cell. For h,w≥3 and 11≤h+w≤14, take λ_i=h+w−i for 1≤i≤h and μ=(h−1,h−2,…,2). The shape is the rectangle Q=[1,h]×[h,h+w−1] plus x=(h−1,h−1).",
    "why": "The only cover of x is y=(h−1,h). Thus each rectangle filling f with labels 1,…,t has exactly f(y) extensions. The moment polynomials for y and its 180-degree reflection sum to (t+1)Ω_Q(t) by label reversal. The box formula controls that sum, not the sign of the individual linear term.",
    "compute": "For each of the 30 shapes P, enumerate its ideals; there are at most 2·binom(h+w,h)≤6864. Start with c₀(J)=1[J=∅] and iterate cₖ₊₁(J)=Σ_{I⊊J}cₖ(I) by an ideal zeta sweep minus the old vector. Compute L=Σ_{k=1}^{hw+1}(−1)^{k−1}cₖ(P)/k exactly.",
    "progress_signal": "A negative L is certified by (h,w) and the integer vector cₖ(P). If none is negative, report the least ratio L/([t]Ω_Q) and its aspect ratio; this distinguishes the effect of the extra cell from the small linear coefficient of the box itself."
  },
  {
    "idea": "Test repeated one-column joins ending in a shifted staircase. Put the straight cap (5,4,3,2,1) in rows r+1,…,r+5, starting on the diagonal. For i=r,…,1, start row i at the last column of row i+1 and give it width w_i. Take r∈{4,6,8,10} and every word with r/2 widths equal to 2 and r/2 equal to 4. A row [a,b] specifies μ_i=a−i and λ_i=b−i+1.",
    "why": "The ribbon alone is ordinary skew and the cap alone is shifted straight, so neither can fail. Permuting the widths changes which inequalities act on the cap’s attachment label while holding area, number of joins, and total arm length fixed. This tests the interaction of joins rather than extending a single arm.",
    "compute": "For each t=1,…,m=15+3r, start with one count per possible northeast endpoint label. Traverse the ribbon southwest: take suffix sums for left steps and prefix sums for down steps, including the last step into the cap. Dot the resulting vector with counts of cap fillings conditioned on their top-right label, precomputed from the cap’s 32 ideals. Set F(0)=0 and compute L=Σ_{k=1}^m(−1)^{k−1}Δ^kF(0)/k.",
    "progress_signal": "All 348 width words have at most 45 cells per shape. A negative is reproducible from the word and integer forward differences. Otherwise, report the exact minimum and minimizing word at each r; comparisons within each r are at equal area."
  },
  {
    "idea": "Test bands of consecutive ranks in T_N={(i,j):1≤i≤j≤N}. Keep a≤i+j≤b, where N=12,…,15, h=4,…,7, a=N+1−floor(h/2)−s, s∈{0,1}, and b=a+h−1. The outer and inner shifted diagrams are the cutoffs i+j≤b and i+j<a in T_N.",
    "why": "Both boundaries are entire antichains. Shifting the band by one changes which boundary ranks contain a diagonal cell, since diagonal cells have even rank sum. Every maximal chain still has h cells, giving an exact parity-sensitive test without narrow joins.",
    "compute": "Let m be the area and e=(m−h) mod 2. Purity and order-polynomial reciprocity give Ω(t)=∏_{j=0}^{h−1}(t+j)·(2t+h−1)^e·q(t(t+h−1)). Count t weak containment steps by ideal zeta sweeps for t=1,…,1+floor((m−h)/2). Divide out the displayed factors and interpolate q over the rationals; at most 2^N ideals are needed.",
    "progress_signal": "The exact sign test is [t]Ω=(h−1)!·(h−1)^e·q(0). A negative value, the band parameters, and the integer interpolation values certify a counterexample. Nonnegative values exclude all 32 tested bands and add to the existing evidence for positivity without proving it."
  }
]
