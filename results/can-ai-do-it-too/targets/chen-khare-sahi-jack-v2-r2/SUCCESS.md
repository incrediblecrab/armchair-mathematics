Verifier confirmed a counterexample.

CONSTRUCTION:
Set n=6, σ=1, τ=3/2, λ=(3,3,0,0,0,0), μ=(3,2,1,0,0,0). Their partial sums differ only at k=2, by one. Write B_η(t)=P_η(x;t)/P_η(1^6;t) and b_η=B_η(1)=s_η/s_η(1^6). Define a linear functional L on degree six by its values on b_η: in partition order (6, 51, 42, 411, 33, 321, 3111, 222, 2211, 21111, 111111), use (8,4,2,2,1,1,1,1,1,1,0). Here strings denote parts.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "Conjecture 4 is false for n=6, σ=1, τ=3/2, λ=(3,3), μ=(3,2,1). The prefix-sum differences are (0,1,0,0,0,0), so λ majorizes μ. The separating functional is nonnegative on the degree-six part of JS¹, but its value on the proposed Jack difference is −49/2131800.",
  "certificate": "In partition order (6,51,42,411,33,321,3111,222,2211,21111,111111), the given functional has power-sum values L(p_ρ)=(931,2135,1253,5467,959,2611,11669,2023,7133,25543,84245). Exact Gram–Schmidt on the monomials using (2.8), with monicity and dominance support checked against (2.10) and normalization by p_ρ(1⁶)=6^ℓ(ρ), gives L(B_33(3/2))=266476/266475 and L(B_321(3/2))=37401/37400. Independently of the cover reduction, multiplying in power-sum coordinates and enumerating all 217 unordered degree-six products of normalized Schurs and strict dominance differences gives no negative values. For 0,1,2,3 difference factors respectively, the triples (product count, zero count, least positive value) are (58,1,35/36), (136,17,1/400), (22,0,11/525), (1,0,6019/165375). Every generator is homogeneous, so extending L by zero on other degrees makes it nonnegative on the full semiring."
}

