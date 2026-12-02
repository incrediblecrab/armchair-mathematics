Verifier confirmed a counterexample.

CONSTRUCTION:
Use n=12, λ=(22,20,18,16,14,12,10,8,6,4,2,0), μ=(13,11,11,11,11,11,11,11,11,11,11,9). To recount directly from the symmetrization, start with a=(22,21,…,11) and target b=(24,21,20,19,18,17,16,15,14,13,12,9). Process i=1,…,12. For each unused target index j, let h_i be the number of previously chosen switched edges ending at i. Choose a subset of {i+1,…,12} of size b_j−a_i+h_i as endpoints of switches starting at i; infeasible sizes give no branch. Mark j used and add the number of previously used indices greater than j to the inversion count. At completion keep exactly 14 switches and tally by inversion parity.

VERIFIER:
VERDICT: {"refutes":true,"reason":"The coefficient of t^52 in the Schur coefficient of s_μ is −2. Every adjacent gap of λ is 2, including the final gap to zero, and μ has exactly 12 parts, so s_μ is nonzero in the required 12 variables.","certificate":"Take n=12, λ=(22,20,18,16,14,12,10,8,6,4,2,0), and μ=(13,11,11,11,11,11,11,11,11,11,11,9). Multiplying the defining symmetrization by the Vandermonde gives the antisymmetrization of x^λ ∏_{i<j}(x_i+t x_j). By the Schur alternant formula, the target exponent is b=μ+(11,10,…,0)=(24,21,20,19,18,17,16,15,14,13,12,9). At degree 52, exactly 14 of the 66 factors choose x_i instead of t x_j. The exact counts of choices yielding a permutation of b are 1072, 1968, 1008, and 114 for inversion numbers 0, 1, 2, and 3, respectively, and zero otherwise. The signed coefficient is therefore (1072+1008)−(1968+114)=−2."}

