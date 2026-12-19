[
  {
    "idea": "For a=2, look for an even-rank plateau in a thin rectangle.",
    "why": "Write G(r,s) for the Gaussian polynomial of an r by s rectangle and D=G(b,c)-G(a,d). Since D is symmetric about bc/2 and starts at zero, the joint claim fails exactly when [q^k](1-q)D is negative for some 1 <= k <= floor(bc/2). For a=2, the slope of G(2,d) on this half is 1 at even k and 0 at odd k. Thus an even-rank plateau of G(b,c) is decisive; an odd-rank plateau is harmless.",
    "compute": "Take 3 <= b <= 7 and b <= c <= 1024 with bc even. Set d=bc/2. Expand (1-q)G(b,c)=prod_{i=1}^b(1-q^(c+i))/prod_{i=2}^b(1-q^i) by exact integer series division through degree d, and inspect every positive even rank.",
    "progress_signal": "A zero at an even k gives the certificate (2,b,c,d;k) with [q^k](1-q)D=-1. No search is needed for a=1: G(1,bc) subtracts exactly one from every coefficient, preserving unimodality and nonnegativity."
  },
  {
    "idea": "For a=3 and b=4, test whether a central plateau becomes a descent in another residue class.",
    "why": "The admissible family is (3,4,3m,4m), m >= 2. There is an exact near miss: at m=2 the Gaussian product gives [q^10]D=[q^11]D=4. This family permits an all-parameter test near the center rather than a cutoff on m.",
    "compute": "Set k=6m-j for 0 <= j <= 48, retaining k >= 1. Let H_r(n)=[q^n]/prod_{i=2}^r(1-q^i), interpreted as the coefficient of the reciprocal product and zero for n<0. For each rectangle (r,s) here, its slope is H_r(k)-sum_{i=1}^r H_r(k-s-i): no two numerator shifts fit below the center. Check m=2,...,25 directly. For m >= 26 all arguments are nonnegative; H_3 and H_4 are quasipolynomials of period dividing 12 and degree at most two by their denominators. For each j and m mod 12, three exact evaluations therefore determine the slope gap polynomial; test its sign on the whole integer ray.",
    "progress_signal": "A negative value supplies explicit m, k and the exact slope gap. Otherwise this excludes every m in the last 49 ranks of the rising half, including residue classes where the gap is exactly zero."
  },
  {
    "idea": "For a=3 and b >= 5, look near k=d for a positive slope that is nevertheless too small.",
    "why": "Up to k=d, the slope of G(3,d) counts solutions to 2u+3v=k; its numerator starts reducing that count at d+1. This tests where the subtracted slope is large, not where the larger Gaussian is flat. The case b=6 is particularly informative: d=2c, and the first positive pair of numerator shifts in G(6,c) does not enter until d+3.",
    "compute": "Scan 5 <= b <= 24 and b <= c <= 192 with 3 dividing bc. Set d=bc/3 and compare both exact slopes for d-24 <= k <= d+24, clipped to 1 <= k <= floor(bc/2). Use the truncated products above; for any negative gap, independently recover the two adjacent coefficients of D by q-Pascal recurrence.",
    "progress_signal": "Report (3,b,c,d;k) and the exact pair [q^(k-1)]D > [q^k]D. The cited theorem favors the statement being true; a clean bounded scan is supporting evidence, not a proof."
  }
]
