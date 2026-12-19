{
  "action": "deepen",
  "reason": "Order 27 is the first unresolved order for ten-point complements. Its order-three subgroup lets one binary rank search certify all 27 translates with just nine rank tests per candidate.",
  "hypothesis": {
    "idea": "Every overlap-heavy ten-point host D in Z/27 admits a binary rank certificate equivariant under translation by 9. Write each position uniquely as j+9r, with 0≤j<9 and 0≤r<3. Give it column (a_j, ω^r b_j) in F₂^u ⊕ F₄^v, where u+2v=10 and ω has order three.",
    "why": "Translation by 9 applies the same invertible map (a,b)↦(a,ωb) to every column. Thus binary rank ten on D+t for t=0,…,8 proves rank ten on every host and caps every compatible family at 1,024. If D occupies p fibers and fills f of them, only f≤u≤p need be tried: each full fiber's column sum lies in the binary block, and first-block projections are constant within each fiber.",
    "compute": "Enumerate affine representatives with distinct-host overlap at least six. For each, search the admissible block dimensions, retaining explicit labels for each success. On unresolved hosts, drop equivariance before running the exact weighted host-mask clique search. Report a counterexample only with n, B, omission generators, a witnessing shift for every generator pair including self-pairs, and at least 1,025 distinct omissions in their downward closure."
  }
}
