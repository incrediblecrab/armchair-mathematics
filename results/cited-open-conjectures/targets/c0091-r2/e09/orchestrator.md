{
  "action": "deepen",
  "reason": "The three-port closure settles triangle assemblies, but not simultaneous compatibility around a triangle-free core. GP(7,2) is a useful target: the bare core rejects every palette, so the search can ask which vertex replacements restore unrestricted feasibility without restoring four-colour feasibility.",
  "hypothesis": {
    "idea": "Replace selected vertices of GP(7,2) by mixed, oriented three-port shores from the cached catalogue, including the order-19 relation. Leave the other vertices bare.",
    "why": "A gadget can admit a boundary state using five or six colours that it cannot realise with four. The overlapping cycles of GP(7,2) may force such a state when the gadgets are assembled, even though no direct join demonstrates that gap.",
    "compute": "Choose a relation at each vertex and require one globally consistent unrestricted assignment of colours to all edge ends. For a bare vertex, its three ends have one colour and the three opposite ends use exactly two other colours. Search by increasing number of replacements. For each feasible choice, solve the same boundary problem at four colours. If a four-colouring exists with local states s_v, block every choice that admits s_v at every v; that witness works for all of them. On the first four-colour rejection, expand the stored shores into an explicit graph, give a vertex-colour witness, and independently certify four-colour UNSAT from the original edge and open-neighbourhood constraints."
  }
}
