{
  "action": "deepen",
  "reason": "The Tits group attains equality, but its remaining maximal stabilizers have not all been tested. A table of marks can test every maximal stabilizer at once without resolving class fusions.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer of the Tits group, or of another simple group with a published table of marks, may give a strictly smaller derangement proportion.",
    "why": "A generator of a cyclic subgroup C fixes a coset of H exactly when C fixes that coset. The generators of all conjugates of C therefore contribute exactly φ(|C|)/|N_G(C)| to δ when the mark |(G/H)^C| is zero, and nothing otherwise.",
    "compute": "Start with the Tits group. For every maximal H, sum φ(|C|)/|N_G(C)| over conjugacy representatives of cyclic subgroups C with zero mark. If its marks table is unavailable, use verified primitive coset characters and sum the sizes of their zero classes instead. Recover 89/325 for the degree-2925 action as a calibration, then apply the marks scan across available nonabelian simple groups. For any strict hit, report G, H, the contributing terms, and the integer comparison 325D < 89|G|, where D is the derangement count."
  }
}
