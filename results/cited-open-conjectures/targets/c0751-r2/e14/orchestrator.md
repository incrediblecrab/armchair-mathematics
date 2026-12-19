{
  "action": "deepen",
  "reason": "No counterexample is certified. The earlier order-three search tested a finite paraboloid patch. At 12 points, the unrestricted family of four equilateral triangles on distinct parallel levels reduces to six real parameters, and a necessary test uses just 18 transverse edge types.",
  "hypothesis": {
    "idea": "Test four triangles with a common threefold rotation axis, allowing arbitrary radii, phases, and distinct heights rather than imposing a paraboloid.",
    "why": "For a horizontal edge direction d, n(d) equals 12 minus the number of triangles contributing an edge parallel to d. Thus each triangle orientation modulo 60 degrees must occur evenly. If all four agree, a common vertical mirror plane contains a site: projection onto its normal contains zero and otherwise opposite pairs, so its count is odd. Only the two-plus-two orientation split remains.",
    "compute": "Write the sites as (ω^k a_i,h_i) in ℂ×ℝ, with ω³=1, ω≠1, k=0,1,2. Normalize a=(1,b,w,tw), with b,t nonzero real and w³ nonreal, and h=(0,1,H,K) with distinct entries. For i<j and r=0,1,2 form the 18 keys ((ω^r a_j−a_i)/(h_j−h_i))³. Every nonzero key must occur at least twice: its three rotated edges have distinct slopes, so a key occurring once gives a sole parallel pair and n(d)=11. Branch on exact key equalities, retaining zero keys and allowing mates that share endpoints. For every surviving real locus, split on remaining secant-parallelism and determinant zeros before checking n(d) and m(d×e). Report a counterexample only with exact parameters and the complete parity certificate."
  }
}
