{
  "action": "synth",
  "reason": "The size-three leaf test is a special case of a Hall obstruction that applies to internal heavy arcs and survives the split of a remainder vertex. It can prune all remaining order-15 profiles before light-arc placement, without treating the one excluded placement as an excluded profile.",
  "hypothesis": {
    "idea": "Use the heavy graph to rule out individual witness shore sizes, then propagate the surviving sizes along each component.",
    "why": "Add the identity matching to the row–column adjacency matrix. Let H be its high-row/high-column graph, including the remainder diagonal, and let b=ℓ−(k−r)+1. Every low row has at most b low-column neighbors because the ℓ light edges contain a matching of size at least k−r. For a critical heavy arc uv, write x=|X| for its witness row shore and d=deg_H(u). Outside the opposite shore Y there are x+k−1 columns. At least k+2−d are low neighbors of u, so at most x+d−3 are high. If x+d−3<k+1−b, X cannot contain a low row. Its other x−1 rows must then avoid v and collectively have at most x−2 neighbors outside N_H(u): the d−1 columns of N_H(u) other than v already consume that many high-column slots.",
    "compute": "For each remaining (k,n)=(4,15) and (3,15) forest, test each heavy edge uv and eligible x by enumerating sets Z of x−1 high rows not adjacent to v. Reject x if none satisfies |N_H(Z) minus N_H(u)|≤x−2. Apply the transpose test at y=n−k+1−x, then the shared-end shore-packing bounds. Keep counts by profile and send survivors to joint cut SAT. Verify any candidate from its adjacency by testing every (k−1)-vertex deletion and recording a sole-crossing cut for every arc."
  }
}
