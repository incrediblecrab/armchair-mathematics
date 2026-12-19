{
  "action": "deepen",
  "reason": "The connected dominating four-set exclusion makes the Camby–Schaudt theorem useful at k=6: a connected P₆-free graph has a connected dominating set D inducing either P₄ or a P₄-free graph. The first case is excluded. In the second, the connected cograph G[D] is a join A∨B. Two cops can therefore change from any pair (a,b) in A×B to any other such pair in one move by crossing sides, without ever letting the robber enter D safely.",
  "hypothesis": {
    "idea": "Test whether two cops maintaining this movable guard pair and one unrestricted cop suffice. A robber defeating that strategy must stay in a single component Q of G−D that resists every choice of guard pair; different components cannot supply obstructions for different pairs.",
    "why": "For each a,b, the same Q must contain an induced hole H missed by both guards: otherwise they can stay put while the third cop clears the robber’s chordal component of Q−N[{a,b}]. The hole has length 4, 5 or 6. There is a further trace constraint: if d∈D sees exactly one endpoint and no other vertex of an induced P₄ in H, prepending d and the guard on the opposite side gives an induced P₆.",
    "compute": "Pin a,b and a missed hole, then one D-neighbor of each hole vertex, allowing repeated witnesses. Enumerate these seeds up to hole symmetry and side exchange; enforce the join edges and induced-P₆ constraints. Extend surviving seeds by the robber replies required when the guards switch pairs and the third cop moves. Separate C₄ from C₅ and C₆, since the P₄ trace constraint is vacuous on C₄. A survivor of this restricted game is only a lead: on any explicit candidate, count induced P₆s and run the unrestricted three-cop evasion fixed point over every opening."
  }
}
