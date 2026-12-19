{
  "action": "synth",
  "reason": "Combine the modulus-four theorem with the rectangle-cut test. In the 18-cell, b=33 slice, rounding up just three cells reaches the proven threshold of 36. A cut certificate can then lift every 24-term witness without enumerating margin pairs.",
  "hypothesis": {
    "idea": "Write M=4B+3·1_S, where |S|=18 and |B|=33. Choose three distinct cells P in S with B_ij≤2 and set C=B+1_P. Seek P such that every 24-term selection X≤C can be realized in M with four times its row and column margins. Since C admits a modulus-four zero sum, this would give a 96-term modulus-sixteen zero sum.",
    "why": "For a rectangle I×J put a=C(I,J) and c=C(Iᶜ,Jᶜ). Over all 24-term selections, the maximum of X(I,J)−X(Iᶜ,Jᶜ) is min(a,24)−max(0,c−12): select inside the rectangle first and in the opposite rectangle last. Thus the exact universal lift test is 4[min(a,24)−max(0,c−12)]≤M(I,J) on every rectangle. A rounding deficit occurs only when the rectangle meets S in one, two, or three cells, all in P. Its deficit is at most three, so c≥13 repairs it.",
    "compute": "Enumerate 18-cell support orbits under arbitrary row and column permutations and transpose; the lift test itself has these symmetries. On each support, search exactly for B∈{0,1,2,3}^S of total 33 blocking every triple P: each triple must contain a saturated cell or admit a deficit rectangle with c≤12. Infeasibility closes the orbit. A surviving B disproves only the universal lift; test its labeled matrices with all admissible modulus-sixteen margins before claiming a counterexample."
  }
}
