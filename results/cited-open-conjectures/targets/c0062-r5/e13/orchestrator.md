{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the row-count censuses miss targets with six or more rows, and the long-tail tests covered only the upper edge at large k. Width four is the first unresolved source width and makes a full-polynomial test of this regime tractable.",
  "hypothesis": {
    "idea": "Test small-k interior coefficients for mixed sources λ=(4^a,3^b,2^c,1^d), with a,b,c,d≥1, against dominated targets μ=(3^r,2^s,1^u), with r,s≥2 and u≥6.",
    "why": "These targets retain both twos and threes after common fours are removed, so the width-three reduction does not apply. At k=2,3, distinct q-layers can contribute to the same interior degree; positivity at the stable edge does not determine its sign.",
    "compute": "At sizes 32 and 36 and k=2,3, compute every indicated pair by exact vertical Pieri inversion. Keep all intermediate partitions of width at most four: this set is closed downward in dominance. Multiply each monic transition coefficient by Hλ and inspect the entire normalized polynomial. For any negative coefficient, report λ,μ,k, its degree and exact integer value, and independently verify that integer by expanding W_{μ′}(t) in the four-variable P_ν(t,t^k) basis and multiplying the λ′ coefficient by Hλ."
  }
}
