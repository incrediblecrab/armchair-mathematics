{
  "action": "deepen",
  "reason": "The evidence favours equality, but the main mod-8 search concentrated all clique slack in one constraint. Spreading it gives a substantially different test: at (k,ℓ)=(3,17), five copies of each residue give the target 40 vertices with every blue clique of size at most 15, one below the allowed 16.",
  "hypothesis": {
    "idea": "Search unrestricted orders of mod-8 words with distributed clique slack. Keep edges blue exactly when the cyclic distance between their residues is at most two; a red triangle is impossible because its three cyclic gaps would each be at least three.",
    "why": "All admissible multiplicities have an exact parametrization. Put q=ℓ−1, B=⌈5q/2⌉, and let s_i=q−(x_i+x_{i+1}+x_{i+2}) be the slack of triple i, with indices modulo 8. Then Σs_i=8q−3B and x_i=3q−B−s_i−s_{i+3}−s_{i+6}: the three indicated triples cover every residue once and i twice. Thus slack compositions enumerate the profiles without guessing weights.",
    "compute": "Search nonconcentrated slack profiles modulo dihedral residue symmetry, prioritizing evenly spread profiles for q=6,8,10,12 and the all-ones profile at q=16. Allow arbitrary vertex orders, not just layers. For any hit, return the residue word and independently compute its exact left-start AP score by interval DP; length B and score at most q certify a counterexample. Record timeouts separately from exhaustive exclusions."
  }
}
