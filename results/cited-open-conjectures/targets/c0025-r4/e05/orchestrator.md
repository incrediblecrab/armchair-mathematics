{
  "action": "deepen",
  "reason": "A table of marks can settle every transitive action of one simple group at once, without resolving class fusions separately for each stabilizer. This gives a systematic exact search beyond the Tits group.",
  "hypothesis": {
    "idea": "Test every nonabelian simple group with a complete table in GAP’s TomLib for a maximal subgroup violating the bound.",
    "why": "An element fixes a coset of H exactly when its generated cyclic subgroup fixes that coset. Each conjugacy class of cyclic subgroups C therefore contributes either zero derangements or exactly [G:N_G(C)]·φ(|C|).",
    "compute": "Write m(H,C)=|(G/H)^C|. For each maximal H, sum D=Σ |G|·φ(|C|)/(|C|·m(C,C)) over cyclic subgroup class representatives C with m(H,C)=0. Check that the unrestricted sum is |G|, then test 325D−89|G|<0. For a violation, report G, H, the omitted cyclic classes and their contributions. Otherwise report the groups exhausted, all ties and the smallest positive gap in δ."
  }
}
