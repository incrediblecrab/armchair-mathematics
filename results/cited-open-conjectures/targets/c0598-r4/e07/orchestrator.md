{
  "action": "deepen",
  "reason": "A dominating biclique permits a move that fixed-guard tests miss: from any opposite pair to any other opposite pair in one turn, by sending each cop across the biclique. This keeps the robber in one component outside the biclique while the third cop pursues without restriction.",
  "hypothesis": {
    "idea": "Every remaining P₆-free graph admits a dominating biclique on which two cops can keep changing opposite anchors while a third cop forces capture.",
    "why": "The guards can choose new anchors after seeing the robber, without reopening the biclique. P₆-freeness constrains how their neighborhoods meet escape paths: if one anchor sees only the first vertex of an induced P₄ outside the biclique, every opposite anchor must meet that P₄, or the two anchors extend it to an induced P₆.",
    "compute": "For biclique sides A,B and each component Q of G−(A∪B), initialize S_x=Q∖N[x] for every mobile-cop vertex x. Delete r from S_x if some y∈N[x], a∈A, b∈B satisfy N[r]∩S_y⊆N[a]∪N[b]. At the fixed point, the exact evasion row for current guards a₀,b₀ and mobile cop x is S_x∖(N[a₀]∪N[b₀]). Test Graphs I and II and the surviving biclique cores first. If a placement survives, test alternative dominating bicliques and then unrestricted three-cop play; a restricted survivor alone is not a counterexample."
  }
}
