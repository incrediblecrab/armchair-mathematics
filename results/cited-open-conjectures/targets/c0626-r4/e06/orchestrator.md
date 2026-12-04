{
  "action": "deepen",
  "reason": "Test the two-atom family in C₂⊕C₃₂³. Here D=95, so a 190-term sequence with N₉₆=0 would refute the conjecture at k=3. The 120 surviving mod-four matrices give a tractable starting point.",
  "hypothesis": {
    "idea": "Some automorphism M may make A·M(A) avoid a 96-term zero sum, where A is the 95-term basis atom.",
    "why": "On x=(i,4z), z∈C₈³, put p(z)=Σzⱼ using residues 0,…,7 and b(z)=p(z)+8·#{j:zⱼ=0}. The two attainable lengths in A are 4p(z)+i and 4b(z)−1−i. Writing u=Bz+4ic modulo eight, an exchange of one term exists exactly when b(u)=p(z)+i or b(z)=p(u)+i. One hit produces a 96-term zero sum and excludes every full lift with that restriction.",
    "compute": "Test the 120·512 mod-eight lifts B at i=0 first, then test the eight offsets c only for survivors at i=1. If any restrictions survive, widen to x=(i,2z) before enumerating full automorphisms. Claim a counterexample only for an explicit full M whose indexed generating product for A·M(A) has coefficient [z⁹⁶e₀]=0."
  }
}
