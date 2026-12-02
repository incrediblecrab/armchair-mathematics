[
  {
    "idea": "A small counterexample may require gaps in the column indices rather than a leading or shifted principal minor.",
    "why": "It suffices to search minors with rows I=(0,...,r−1) if columns are unrestricted. In the paper's alternant formula, an arbitrary minor has two Schur factors. Their Littlewood–Richardson expansion expresses it as a nonnegative integer sum of minors with these consecutive rows. A negative coefficient must survive in at least one summand.",
    "compute": "Set C_n(t)=P_{n+1,1}(1,t)=∏_{h=1}^n(h+(n+1−h)t). Enumerate every J⊆{0,...,12} of size r≤6, including sets with multiple internal gaps. Cache the exact polynomials F(∅)=1 and F(J)=Σ_p (−1)^(r+p) C_{r−1+j_p}(t) F(J without j_p), with positions p numbered from 1. Put D=r(r−1)/2+ΣJ. By symmetry, inspect only [t^k]F for k≤D/2.",
    "progress_signal": "A negative integer [t^k]F gives the certificate (I,J,a^(D−k)b^k,coefficient). If all pass, the Littlewood–Richardson bound ν₁≤λ₁+μ₁ also rules out every rank-r minor with max(I)+max(J)≤r+11, even when both lists have gaps."
  },
  {
    "idea": "A large common index shift may expose a negative coefficient in the first few powers of b, near the factorial specialization b=0.",
    "why": "For H_ij(t)=C_{s+i+j}(t), 0≤i,j<r, the constant determinant is exactly ∏_{j=0}^{r−1} j!(s+j)!. Relative to the identity-permutation term ∏_j(s+2j)!, this becomes small as s grows. The constant term stays positive despite strong cancellation; the fixed-shape moment theorem does not determine the signs of its perturbation coefficients.",
    "compute": "Test r∈{6,10,14} and s∈{8,32,128}. Multiply the defining factors of C_n only modulo t^6. With A=H(0), compute det(H)=det(A) det(Id+A^(-1)(H−A)) modulo t^6 over the rationals. The second determinant has identity constant matrix, so truncated-series elimination has unit pivots.",
    "progress_signal": "For 1≤k≤5, a negative coefficient after multiplying back by det(A) certifies the minor with I=(0,...,r−1), J=(s,...,s+r−1) and monomial a^(r(s+r−1)−k)b^k. A clean run excludes these edge coefficients and, by symmetry, the opposite edge without expanding the full minors."
  },
  {
    "idea": "Test the central coefficient of parity-paired minors whose top coefficient in the symmetric basis is already negative.",
    "why": "Write S=a+b, Q=ab. For odd m and even d, concatenate the pairs (du,du+1) to form I and (du+1,du+2) to form J, for u=0,...,m−1. At S=0,Q=1, odd moments vanish and the reordered minor has two identical off-diagonal blocks B_uv=((d(u+v)+1)!!)^2. Thus its value is −det(B)^2. This negative term contributes only to the central ordinary coefficient. It is not itself a certificate: at m=1 the minor is 2S^4+4QS²−Q², whose central coefficient is still 19.",
    "compute": "Test (m,d)=(3,4),(3,6),(5,4),(5,6),(7,4). Put D=ΣI+ΣJ. Pair factors h and n+1−h in each moment: their product is h(n+1−h)S²+(n+1−2h)²Q; retain the middle factor (n+1)S/2 for odd n. At S=1,Q=z, compute the determinant Σ_j g_j z^j by exact integer evaluation and interpolation through degree D/2. Recover the ordinary central coefficient as Σ_j g_j binom(D−2j,D/2−j).",
    "progress_signal": "Only a negative reconstructed sum certifies [a^(D/2)b^(D/2)]<0 for the stated I,J. If it stays positive, the same g_j give every other ordinary coefficient by replacing D/2−j with k−j, so the entire parity-paired minor can be cleared without another determinant."
  }
]
