{
  "action": "deepen",
  "reason": "Finish the bounded C₆₄³⊕C₂ atom-lift search. The 512 lifts of each exceptional matrix can be tested together: for a fixed low-digit vector z, the lift matrix H matters only through the three bits H(z mod 2). A 64-sum eliminates a candidate by the proved k=3 sieve; a 192-sum eliminates it directly.",
  "hypothesis": {
    "idea": "Test whether S=U·M(U) misses length 192 for an exceptional lift, where U=e₁⁶³e₂⁶³e₃⁶³f(e₁+e₂+e₃+f), ord(f)=2, and M is an automorphism. Here D=191, k₀=3, and |S|=382 is exactly the required length.",
    "why": "First use only the six repeated terms. Write the long block as A=A₀+32H. If y=z+32w counts the selected M(eᵢ), with z∈{0,…,31}³ and w∈F₂³, the required counts of eᵢ are uniquely x=[−Ay]₆₄. Thus eight high-digit choices suffice for each z and value of H(z mod 2), independently of the short-coordinate completion.",
    "compute": "Reduce the 73,728 exceptional A₀ by row and column permutations. For each z set x₀=[−A₀z]₃₂ and t=((−A₀z−x₀)/32) mod 2. For each u∈F₂³ and w∈F₂³, test whether Σz+Σx₀+32(wt(w)+wt(t+u+(A₀ mod 2)w)) is 64 or 192. A hit rules out every H with H(z mod 2)=u and every short row b with b·z=0 mod 2. For survivors enumerate all M(f)=(32c,1) and all 16 subsets of the four singleton terms, including their length and group-sum offsets. Independently run indexed integer DP on any apparent miss; report a counterexample only with explicit A,b,c and F(192,0)=0."
  }
}
