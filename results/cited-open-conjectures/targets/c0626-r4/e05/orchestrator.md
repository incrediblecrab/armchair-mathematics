{
  "action": "deepen",
  "reason": "Target the 1,560 unresolved parity bases in C₄⊕C₁₆⁵. One exchange test can constrain many matrix lifts at once, so the five-dimensional search need not enumerate 2²⁵ lifts per basis.",
  "hypothesis": {
    "idea": "Some automorphism M makes A·M(A) avoid an 80-term zero sum, where A contains three copies of the short unit, fifteen copies of each long unit, and one copy of their sum v.",
    "why": "D=79 and the predicted threshold is k=5. The sequence has exactly 158=80+D−1 terms. Since both atoms sum to zero and have length 79, an 80-term zero sum exists exactly when equal-sum selections from the two atoms differ in length by one.",
    "compute": "For x=(a,4z), write Mx=(ua,4(Bz+ac)), with z,c in C₄⁵ and u odd. Fix a surviving binary basis B₀ and write B=B₀+2H. At a=0, group z=p+2t by parity p: the unknown part of Bz is just 2Hp for all 32 choices of t. For each p, discard every value of Hp yielding a difference of one between F(x) and F(Mx), where F(x)={w(x),1+w(x−v)} and w sums least residues. Solve the remaining joint constraints by enforcing linearity of H. For a≠0, split c=c₀+2c₁ and apply the same filter to Hp+(a mod 2)c₁. For any surviving restriction, test full automorphism lifts; certify a counterexample only by giving M explicitly and computing the full indexed coefficient N₈₀=0."
  }
}
