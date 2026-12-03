[
  {
    "idea": "A negative coefficient may appear where two q-degrees stop overlapping for large k. Test λ=(4,3,1) against μ=(3,3,1,1), (3,2,2,1), and (2,2,2,2).",
    "why": "The paper checked these shapes only through k=10. Substituting q=t^k shifts consecutive q-degrees apart by k, so a cancellation at k=10 need not persist. At the edges of these shifts, infinitely many k can be tested exactly.",
    "compute": "Compute F(q,t)=⟨J_λ(q,t),Q′_μ(t)⟩=Σ f_ij q^i t^j using the ordinary Hall pairing. Put D=deg_t F. At d=ak+h, the normalized coefficient is Σ_{ik+j≤d} f_ij binom(d−ik−j+7,7). For each q-degree a and −1≤h≤D, the summation set is fixed for k>D, so this is a polynomial in k of degree at most seven. Isolate its real roots and test integer k>max(D,10) in each sign interval; check 11≤k≤D directly.",
    "progress_signal": "A negative value gives an explicit (λ,μ,k,d) and an exact binomial-sum certificate. If none occurs, these boundary degrees are ruled out for every k>10, not just a finite sample."
  },
  {
    "idea": "Look for a failure at a balanced three-row target: λ=(2m+ε,m−ε), μ=(m,m,m) or (m+1,m,m−1), with m=5,6,7, ε=0,1, and k=2,3.",
    "why": "These sizes start just beyond the verified range. All three variable pairs can contribute to the same target exponent in the signed kernel of §4.1. Three variables suffice exactly because every Hall–Littlewood function with more than three rows vanishes there.",
    "compute": "Construct P_λ(z₁,z₂,z₃;t^k,t) by Macdonald horizontal-strip branching and multiply by ∏_{x∈λ}[k·arm(x)+leg(x)+1]_t to obtain the normalized integral form. Extract [z^μ] after multiplying by ∏_{i<j}(1−z_j/z_i)/(1−t z_j/z_i), expanding in z_j/z_i as in (4.2). Inspect every coefficient of the resulting univariate polynomial.",
    "progress_signal": "For a negative [t^d], independently recover the same entry by triangular subtraction in the three-variable Hall–Littlewood P basis. Agreement certifies the sign without relying on the kernel expansion convention."
  },
  {
    "idea": "Test staircase sources λ=(a,a−1,…,1), a=5,6,7, against near-column targets μ=(2^r,1^(n−2r)), n=|λ|, r=2,3, at k=2,3.",
    "why": "The single-column target is a positive control: its normalized coefficient is [n]_t! q^{n(λ′)} at q=t^k. Introducing repeated parts of size two replaces that product by an alternating sum from (7.2). This tests cancellation in targets with many rows without building the degree-n transition matrix.",
    "compute": "Write P_μ(t)=Σ_j F_j(t)e_j e_{n−j} by (7.2), set q=t^k and Y=1/(1−q), and compute A_j=[z^j]J_{λ′}(t,q)[Y+zY]. By Hall duality (2.11)–(2.13) and Macdonald duality, the desired entry is (∏_i(t;t)_{m_i(μ)})Σ_j F_j A_j/(1−t)^n. Only j≤r is needed: use zY=z+qzY and one-variable branching, removing horizontal strips of at most r boxes, with base J_σ(t,q)[Y]=q^{n(σ)} from §2.6.",
    "progress_signal": "Recover the column control at r=0, then test the fully summed, normalized entry at r=2,3. A certificate consists of λ, μ, k, d and the exact contributions of the at most four summands to a negative [t^d]; a negative summand alone does not count."
  }
]
