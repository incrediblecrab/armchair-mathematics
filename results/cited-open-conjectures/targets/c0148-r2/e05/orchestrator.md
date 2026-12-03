{
  "action": "deepen",
  "reason": "The large-h chamber computations suggest a stronger reduction: for every fixed partition μ, Wilson positivity may hold for all sufficiently large h. A proof with a computable threshold would confine the counterexample search to finitely many h per shape.",
  "hypothesis": {
    "idea": "Prove eventual positivity by treating the edge d<h exactly and the interior uniformly at scale d/h.",
    "why": "Write Mλ(q,u)=(-1)^n[sλ]u^S Jμ(X;q,u⁻¹), so fλ=Mλ(q,q^h)/(1-q)^n. At q=1, the Macdonald factorization predicts Mλ(1,u)=([sλ]∏j e_{μ′j})∏c(1-u^{leg(c)+1}). The Schur multiplicity is positive for every dominated λ. Consequently the leading interior profile is that multiplicity times the convolution of interval indicators of lengths leg(c)+1, strictly positive on (0,S).",
    "compute": "Verify the factorization and derive the uniform estimate [q^d]fλ=h^(n-1)Bλ(d/h)+Oμ(h^(n-2)) from the exact binomial coefficient formula, including at the knots. For d<h only Mλ(q,0) contributes; identify it as [sλ′]H̃μ(X;q,0), which is nonnegative. Reciprocity then leaves only h≤d≤D/2, where the profile has a positive minimum away from both endpoints. Make the error bound effective and test it on μ=(4,3,2) against exact chamber coefficients. A negative error term or forward difference is not a counterexample; require an actual negative coefficient."
  }
}
