{
  "action": "deepen",
  "reason": "The sharp examples miss by exactly one unit. Gluing at most 2k of them can turn that into a strict violation if the interface forces even one block below its independence maximum. This gives a precise obstruction to search for without guessing vertex weights.",
  "hypothesis": {
    "idea": "Find a planar gluing of near-tight blocks whose maximum independent sets cannot agree on their shared vertices. Start at k=2 with two to four minimum-repair chains of different lengths, including the 27-vertex example. Glue along nonclique interfaces, such as rotated facial cycles or multiple boundary arcs.",
    "why": "Give each quotient vertex weight equal to its number of preimages. For h blocks with orders n_i and independence numbers α_i satisfying kn_i−(2k+1)α_i=−1, the total weight is W=Σn_i. If no compatible tuple of block maxima exists, then M≤Σα_i−1, so kW−(2k+1)M≥2k+1−h>0 for h≤2k.",
    "compute": "Tabulate the boundary restrictions of every maximum independent set for each block and interface. Match these signatures under boundary identifications, checking joint compatibility across all blocks rather than just pairwise compatibility. For an empty match, output the explicit quotient and multiplicity weights, verify simplicity, planarity and odd girth, and compute the exact weighted independence maximum. Skip vertex- and edge-clique sums, which cannot increase the fractional chromatic number."
  }
}
