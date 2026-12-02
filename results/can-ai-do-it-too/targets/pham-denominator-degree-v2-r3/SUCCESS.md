Verifier confirmed a counterexample.

CONSTRUCTION:
Use the cyclic concatenation P=(ST)(ST)(TS)(TS), with S=WBB and T=WWBB. For the row computation encode B=1, W=0 and sum over all 28 rotations.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "P=(ST)(ST)(TS)(TS), with S=WBB and T=WWBB, has 28 distinct rotations, so it is primitive. Its reduced denominator has degree 21, strictly less than |P|=28.",
  "certificate": "For each rotation b repeated to length m, the original row sizes are r_j=m-j+b_j (1-based, B=1). I counted reverse paths by deleting one representative of each distinct eligible size r>=h, starting at h=m-2+b_m and updating h to r-2. This update follows because the surviving rows gain one and the new partition length equals the played row's current size. Through depth 84 only original rows j<=169 can be played, since h drops by at most two per move; newly created singleton rows stay ineligible for m>=2408. Thus the counts stabilize. Summing path counts g_n over all rotations and subtracting g_{n-1} removes paths starting with a cycle edge (g_{-1}=0). Exact reconstruction from the resulting levels 0 through 84 gives H_P=R/Q, where F=x^4+4x^5+7x^6+6x^7, Q=(1-F)(1+F^2), and R has ascending coefficients [28,12,24,40,41,-12,-87,-84,61,247,988,2552,4664,6645,7968,7667,3603,-5182,-13257,-13486,-5944,1112,2112,288]. These 85 coefficients certify the identity: by Theorem 1.2 the cross-multiplied difference has degree at most 56+28=84. Exact polynomial gcd(R,Q)=1 over the rationals, and deg(Q)=21."
}

