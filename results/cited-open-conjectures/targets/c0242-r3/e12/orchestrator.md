{
  "action": "deepen",
  "reason": "At 8280, the prime 4127 extends the known zero ends through layer 26 without a search. That leaves only 11 unknown bits per side for the next prime, 8243, making an unrestricted exact join practical.",
  "hypothesis": {
    "idea": "After complement normalization, descending prime joins may confine every surviving profile at 8280 far enough from the center to rule out moment cancellation.",
    "why": "Set T_j=F(j)−2F(4127+j)+F(8254+j). The known zeros leave T supported on 0–3 and 23–26, with T_2,T_3,T_23,T_24 binary. The first difference row gives T_0−23T_1+253T_2−1771T_3−T_23≡0 mod 4127. Its absolute value is at most 2073, so it vanishes over the integers. Dominance forces T_3=T_2=T_1=0 and T_0=T_23. The reflected row forces T_23=T_24=T_25=0 and T_26=T_3. Thus every T_j vanishes; each remaining outer bit must equal twice a central bit, so both are zero.",
    "compute": "Start with zeros on [0,26], [4127,4153], and [8254,8280]. For s=8243, F(s+j)−F(j) can be nonzero only on j=0–10 and 27–37. Match all 2^11 labeled assignments on each side using the four shifted order-34 difference residues modulo s. If only zero matches, the ends clear through 37 and the 8237 join has just six bits per side. Continue descending, retaining every match and imposing no reflection symmetry. Use an exact leading-layer bound if confinement suffices; accept a counterexample only with an explicit nonconstant profile and four exactly vanishing integer moments."
  }
}
