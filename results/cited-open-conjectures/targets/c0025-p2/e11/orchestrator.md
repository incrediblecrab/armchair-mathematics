{
  "action": "deepen",
  "reason": "The Co₃ computation gives faithful models for both HS and McL: HS is a maximal subgroup, and McL is the derived subgroup of McL:2. This makes their untested maximal stabilizers accessible without relying on multiplicity-free characters or tables of marks.",
  "hypothesis": {
    "idea": "Test whether a remaining maximal-stabilizer action of McL or HS falls below 89/325, starting with McL, whose involution action already comes within 0.023 of the bound.",
    "why": "The verified Co₃ class labels can screen stabilizers cheaply. Distinct cyclic G-classes met by H require distinct cyclic H-class witnesses, even when several G-classes fuse in Co₃.",
    "compute": "For each remaining maximal H<G, match cyclic H-classes K to cyclic G-classes L only if they are Co₃-conjugate and |N_H(K)| divides |N_G(L)|. Give each matched L weight φ(|L|)/|N_G(L)|. If the maximum matching weight is W, then δ(G/H)≥1−W. Where this does not exclude a violation, resolve the candidate matches by conjugacy in G and compute D=Σ[G:N_G(L)]φ(|L|) over exactly the omitted classes. Report a counterexample only if 325D<89|G|, with H and the omitted classes identified."
  }
}
