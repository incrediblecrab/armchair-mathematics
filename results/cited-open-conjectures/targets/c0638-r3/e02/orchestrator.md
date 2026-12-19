{
  "action": "deepen",
  "reason": "The sampled families do not test adjacent lengths across the whole transition region. One exact coefficient table can scan that region for every n up to a cutoff, rather than testing another isolated curve.",
  "hypothesis": {
    "idea": "A finite counterexample, if present, may lie at a length skipped by the sampled curves on either side of 2√n.",
    "why": "The positive curvature reported at k=2√n does not control neighboring lengths, and the reported upper-tail bound starts farther to the right.",
    "compute": "Budget 32 runs. Use the logged Toda recurrence to scan every interior k for n≤256, then every 2≤k≤127 for 257≤n≤1024; the latter range includes the edge and overlaps the reported upper-tail bound even at n=1024. For each block with maximum size N and largest required determinant index J, start F₁ through degree N+J. If using CRT, reconstruct cumulative counts with modulus greater than N! before differencing. Check D=M²−LR exactly. For any negative entry, independently recompute the three counts and return (n,k,L,M,R,D). Otherwise report the scanned ranges and the exact minimum D/(LR) within the transition band 4n≤k²≤15n, comparing ratios by cross-multiplication."
  }
}
