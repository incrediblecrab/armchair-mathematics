{
  "action": "swarm",
  "reason": "Start with p-groups, where D(G) is exact. Search at k = ceil(D(G)/n) first: one sequence of length kn+D(G)-1 with no zero-sum subsequence of length kn disproves the conjecture. A search restricted to k=1 or to groups with unknown D(G) is less informative.",
  "hypothesis": {
    "idea": "Test three sources of forbidden lengths: binary linear codes missing a middle weight, repeated affine configurations in odd characteristic, and mixed-exponent p-groups where a cyclic quotient restricts subsequence counts.",
    "why": "For G=C_2^r at the threshold, the target weight 2k is within one of half the sequence length. A parity-check matrix with r rows and no kernel word of weight 2k gives a witness directly. For the other families, multiplicities and quotient congruences give independent ways to rule out the target length.",
    "compute": "For G=⊕ C_{p^{a_i}}, use D=1+Σ(p^{a_i}-1), n=max p^{a_i}, and N=kn+D-1. Search binary matrices with N columns by exact weight enumerator; search the other families by support and multiplicity. For every candidate, independently compute [y^{kn}e_0]∏_{g∈G}(1+y e_g)^{m_g} over the integer group ring. Accept only coefficient zero with Σm_g=N, and retain the explicit columns or multiplicities."
  }
}
