{
  "action": "deepen",
  "reason": "Test rings of two-port lobes. Compatible pairs need not admit a colouring around a whole ring, and an exact profile calculation can test rings of arbitrary length without enumerating every graph separately.",
  "hypothesis": {
    "idea": "A cyclic sequence of edge-deleted cubic graphs may force incompatible choices when its last seam closes. Start with Petersen, the 16-vertex rim requiring two B vertices, and the seven pentagon examples requiring an extra hit.",
    "why": "Deleting a nonbridge edge from a simple cubic graph leaves its endpoints at distance at least two. In a ring of at least two disjoint lobes, a shortest path crossing two seams therefore has length at least four. Every packing conflict is internal to one lobe or crosses exactly one seam, so port profiles are exact.",
    "compute": "For each oriented lobe, tabulate jointly realizable left and right port profiles: the distance to each colour, capped at its radius s. Across a seam require dR+1+dL>s for every colour. Compose each lobe relation with the seam relation, then search Boolean relation products, retaining a generating word for each product and distinguishing lengths zero, one and at least two. A word of length at least two closes exactly when its product has a diagonal entry. For a diagonal-free product, output the explicit ring and independently certify it by giving a surviving odd cycle for every eligible B and every maximal eligible A disjoint from B, using intact-ring distances."
  }
}
