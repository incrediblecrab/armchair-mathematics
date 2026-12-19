{
  "action": "deepen",
  "reason": "Eight repeated-sector disks force the three middle vertices to use at most two colors. The hub already neighbors all three. Deleting edges could turn this restriction into a contradiction without adding neighbors that destroy the forcing.",
  "hypothesis": {
    "idea": "Peel edges from the outer face until the hub's neighborhood is exactly the three middles, while preserving the constraints that force them to use at most two colors.",
    "why": "Edge deletion preserves the forcing in a useful direction: if each vertex losing an edge retains degree at least three, every valid coloring after deletion was valid before deletion. But a degree-three hub must see three distinct colors. In the six all-equal examples, it even suffices to leave any degree-three vertex adjacent to two forced-equal middles.",
    "compute": "Recover the eight embedded disks and search for deletion sets forming a tree in the plane dual rooted at the outer face, so the primal stays connected and all surviving bounded faces remain triangular. First enforce the degree bound at every changed vertex. If blocked, extract an UNSAT core for the original neighborhood constraints plus the assertion that the middles are rainbow; the degree bound is needed only at changed vertices whose constraints occur in that core. For any hit, output the edge list and rotation system, verify the faces, and independently certify UNSAT for the final graph's actual open-neighborhood constraints with no equality assumptions."
  }
}
