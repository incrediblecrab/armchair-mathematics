{
  "action": "deepen",
  "reason": "At (7,4), the checked height-four exclusion makes a five-vertex blue path mandatory in any K21 counterexample. Fixing only its first, middle and last vertices covers every remaining coloring with 489 position triples up to reflection.",
  "hypothesis": {
    "idea": "Anchor x<y<z with both witness sets nonempty: L consists of u with x<u<y and xu,uy blue; R consists of v with y<v<z and yv,vz blue. Split on the color of xz.",
    "why": "For every u in L and v in R, uz and xv must be red to avoid a blue monotone C4. If xz is blue, xy, uv and yz must also be red: each would otherwise complete a three-edge blue path from x to z. This forces the entire L-by-R rectangle red in that branch.",
    "compute": "Run exact SAT on both branches for each triple with gaps at least two, retaining the unrestricted avoidance constraints and imposing no height cap. For a SAT result, export the coloring and independently count both red path orientations and blue cycles on increasing subsets. If all branches are UNSAT, check their proofs: together with the height-four exclusion and K20 witness, they establish R_ref(P7_alt,C4_mon)=21."
  }
}
