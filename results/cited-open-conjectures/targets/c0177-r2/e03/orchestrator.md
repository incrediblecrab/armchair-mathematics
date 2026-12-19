{
  "action": "deepen",
  "reason": "The bridge search found profiles that always fit across one edge. A three-edge cut tests whether the same colouring can satisfy all three attachments at once. Exact port profiles make this test reusable across many joins.",
  "hypothesis": {
    "idea": "Two individually colourable vertex-deleted cubic graphs may have no compatible colourings under some matching of their three exposed ports.",
    "why": "The three new edges form a matching, so a shortest path of length at most 3 crosses the cut at most twice. A path crossing once is detected by distances to the ports. A path crossing twice must have length 3, so it matters only when both endpoints have the 3-packing colour and their matched ports are adjacent on the other side.",
    "compute": "Delete each vertex in turn from connected simple cubic bases through order 14, retaining connected lobes; include the sharp 16-vertex rim and 30-vertex pentagon example. For each lobe colouring, record each port's distance to each colour c, capped at its threshold s_c (also use the cap for an empty class). Test all six port matchings, including self-joins. Profiles fit exactly when d_L(p,c)+1+d_R(q,c)>s_c at every matched pair pq for every c, and neither side has two colour-3 ports whose partners are adjacent. One fitting pair settles a join positively; exhaust the profiles before declaring incompatibility. For any failure, output the joined edge list and independently certify it by giving a surviving odd cycle for every eligible B and every maximal eligible A disjoint from B."
  }
}
