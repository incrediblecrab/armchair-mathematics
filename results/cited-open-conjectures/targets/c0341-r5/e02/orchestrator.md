{
  "action": "extremes",
  "reason": "The previous subdivision search fixed both k and the subdivision lengths. On a fixed weighted seed, an integer program can instead test every k and every odd replacement length at once, with an exact independence certificate.",
  "hypothesis": {
    "idea": "A planar seed with overlapping short odd cycles may admit a weighting for which lengthening a few low-weight edges raises the odd girth cheaply enough to preserve a positive margin.",
    "why": "Give seed vertices nonnegative integer weights w, with total W and maximum independent weight A. Replace edge uv by a path of length 2t+1, giving each new vertex weight c=min(w_u,w_v). This adds exactly tc to A: a seed optimum extends with gain tc; selecting both endpoints instead loses c inside the path, enough to pay for dropping the lighter endpoint. The argument applies simultaneously to all replaced edges. Thus the new margin is exactly kW−(2k+1)A−Σ_e t_e c_e.",
    "compute": "Start with small planar triangulations and triangle-free seeds outside the tested pentagonal family. For each, test unit weights and integer-scaled fractional-coloring dual weights, computing A exactly. Solve for integers k≥2 and t_e≥0: impose |C|+2Σ_{e∈C}t_e≥2k+3 for every odd seed cycle C, and Σ_e t_e c_e≤kW−(2k+1)A−1. Odd replacements preserve cycle parity, so these constraints test the actual odd girth. For any feasible solution, output the seed, weights, k and lengths, then independently verify odd girth and maximum independent weight on the expanded graph."
  }
}
