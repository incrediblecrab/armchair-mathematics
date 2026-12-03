{
  "action": "deepen",
  "reason": "The three-gap boxes already give strong positive evidence for short sources. A width-three search tests a different regime: both the source length and the number of strict dominance inequalities can grow with the parameter, while column Pieri rules still give an exact triangular computation.",
  "hypothesis": {
    "idea": "Test λ=(3^r,2^r,1^r) against every μ=(2^s,1^(6r−2s)), 1≤s<3r. These pairs have strict dominance at every proper prefix before μ ends, so neither a shared leading row nor an equal-length determinant reduction removes the difficult case.",
    "why": "At fixed size, a product of at most three elementary functions expands only into shapes of width at most three. Thus one pair of small transition matrices gives every target coefficient, without truncating the alphabet and losing long targets.",
    "compute": "For n=6r, index rows and columns by partitions of width at most three. Form A(q,t) by expanding each e_{ν′} in monic Macdonald P via vertical-strip Pieri. Solve A(q,t)B=A(0,t); then F=c_λ(q,t)B_{λμ}, with c_λ the integral-form hook product. Start at r=2 and increase r, testing all k by the existing breakpoint method before enlarging the family. Use s=0 as the exact control H_k=t^(5rk)[6r]_t!. If a full coefficient is negative, verify that specific (r,s,k,d) independently by binary HHL extraction."
  }
}
