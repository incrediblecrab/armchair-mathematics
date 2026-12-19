{
  "action": "synth",
  "reason": "The evidence favors positivity. The q=1 specialization suggests a way to certify all sufficiently large k for every fixed pair, rather than repeating the 1,050 strip checks for each new pair.",
  "hypothesis": {
    "idea": "For each λ≤μ there is an effective cutoff beyond which the normalized Schur coefficient is positive from degree k to the reciprocity midpoint. Below degree k the coefficients are already stable, so only finitely many k need testing.",
    "why": "Write n=|μ| and F=[s_λ]J_μ. Verify F(1,t)=K∏_c(1−t^(leg(c)+1)), where K=[s_λ]e_{μ′}>0. Set G=(F(q,t)−F(1,t))/(q−1). After specialization and normalization, the main term is B_k=K∏_c[k(leg(c)+1)], while the error is −G(q,q^k)/(1−q)^(n−1). At degree k−1, B_k has coefficient K binom(k+n−2,n−1). By symmetry and unimodality it is at least this large through degree deg(B_k)−(k−1). For n≥3 and large k this interval contains the required midpoint, whereas the error there is only O(k^(n−2)).",
    "compute": "Make the cutoff explicit: with M=floor(D/2), require M≤deg(B_k)−(k−1) and K binom(k+n−2,n−1)>||G||₁ binom(M+n−2,n−2). Certify both inequalities for all k beyond the cutoff, splitting by parity to remove the floor. Apply this first to every pair at the smallest size lacking an all-k census; use exact strip bounds if the norm cutoff is too loose for enumeration. Verify any negative hit independently from (2.1), (1.1), and the SSYT basis change."
  }
}
