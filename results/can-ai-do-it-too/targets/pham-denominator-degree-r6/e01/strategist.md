[
  {
    "idea": "Test the explicit length-28 necklace P=AABB, where U=BWW, V=BBWW, A=UV and B=VU. The predicted denominator degree is at most 21. P is primitive: its cyclic black-run lengths are 12122121, which have no shorter period.",
    "why": "Scan original row heights downward. At consecutive multiplicities (0,1), any reverse history continuing below the singleton must use it, so the last two occupancy counts reset to (0,1). The return weights across U and V are u=x²+2x³ and v=x²+2x³+3x⁴. Thus A and B have the same return weight f=uv. If their stopping polynomials are E_A and E_B, the four-phase numerator is E_A+f E_A+f² E_B+f³ E_B. It and every cyclic shift are divisible by 1+f.",
    "compute": "Check the stop/return pairs for U and V by the height scan in the next idea: they should be (1+x+x²,u) and (1+2x+3x²+3x³,v). Independently compute H_P through degree 84 from P^86 and set Q=(1-f)(1+f²)=(1-f⁴)/(1+f).",
    "progress_signal": "The decisive certificate is N=(QH_P) truncated through degree 56 and zero coefficients of QH_P at every degree 57 through 84. By Theorem 1.2, cross-multiplication then proves H_P=N/Q exactly; deg Q=21<28, whether or not further cancellation occurs."
  },
  {
    "idea": "Look for a pole lost only when rotation contributions are added. Test primitive P=U followed by the color complement of U, for every binary U of length 3 through 8.",
    "why": "A half-turn pairs rotations without making P a power. The paired trees need not be equal: the hypothesis is that their numerators cancel modulo a common denominator factor. Comparing individual trees with their sum distinguishes this mechanism from a factor already absent in every tree.",
    "compute": "For p=|P|, take d=3p and k=d+2. At each rotated root λ of P^k, compute its unpruned series g through degree d. Scan original heights h downward: choosing t copies of h contributes x^t binom(q+t-1,t), where q=u_{h+1}+u_{h+2}+1_{h≥length(λ)-1} and u_j is the number chosen at height j. Use weight 1 for t=0. These are exactly the insertion slots: consecutive original heights satisfy h_next≥h_prev−2 by the reverse rule, and newly created unit rows cannot be played within this depth. Retain only the last two counts and truncate at degree d. Reconstruct the individual fractions and H=(1-x)sum(g) using the bounds in Section 5.",
    "progress_signal": "Find a factor other than 1-x present in the least common denominator of the individual trees but absent after summation. Record the paired numerators modulo that factor and the reduced fraction for H; agreement through degree 3p certifies the latter by Theorem 1.2."
  },
  {
    "idea": "Test for an intrinsic cancellation at a single reset in two-run necklaces P=B^a W^b, with a,b≥2 and a+b an odd prime at most 47.",
    "why": "There is only one missing original height per period. From its following singleton, the stopping polynomial E and return polynomial F can be computed without summing rotations. A common factor of E and 1-F would remove a pole from every tree, without complementary phases or reordered blocks.",
    "compute": "Start the height scan with occupancy counts (0,1) and no initial insertion slot. Process the multiplicities 1^(b-2),2,1^(a-1),0,1, where exponents denote repetitions. Split the resulting polynomial according to whether the final singleton was skipped (E) or used (F). Compute gcd(E,1-F) over the rationals for each pair.",
    "progress_signal": "A positive-degree gcd is sufficient: report a,b,E,F and the factor. The continuation series at the reset is exactly E/(1-F), and each rotated root has only a finite prefix before that reset. Thus its reduced denominator also bounds the denominator of H_P and has degree strictly below a+b."
  }
]
