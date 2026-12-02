[
  {
    "idea": "At (k,ℓ)=(5,8), look for a 32-vertex avoider whose longest increasing red path has exactly five vertices, but whose five path levels interleave.",
    "why": "Each level is a blue clique, so its capacity is seven. The five levels have only three unused places at C=32. Interleaving them changes which blue alternating paths exist, while every red MC₅ must still visit levels 1,2,3,4,5 in order and close from 1 to 5.",
    "compute": "Use one SAT run for each level-size profile (4,7,7,7,7), (7,5,7,6,7), and (6,7,6,7,6). Starting from sorted levels, allow all six shuffles of the last two and first two vertices at each boundary, independently: 1,296 order words per profile. Force nonincreasing-level edges blue. Increasing jumps of two or more levels, except 1→5, can safely be red: none can participate in a red MC₅. Leave the remaining edges free and separate blue AP₈ copies by interval dynamic programming.",
    "progress_signal": "Emit the level word and edge bits if independent checking finds zero red MC₅ and longest blue alternating path at most seven. That refutes the conjecture upward; checked UNSAT excludes only the specified shuffles and profile."
  },
  {
    "idea": "At (3,13), search triangle-free difference graphs modulo 31 in nonlinear vertex orders, then delete one vertex to reach C=30.",
    "why": "A symmetric difference set S with (S+S) disjoint from S forbids red triangles in every order. This separates triangle avoidance from the order search without imposing the five blue cliques of a C₅ blow-up or the fixed matchings of the two-side construction.",
    "compute": "Enumerate the 2¹⁵ subsets of residue pairs {±d}; retain inclusion-maximal sum-free sets, since adding admissible red differences can only destroy blue paths. Colour xy red iff x−y belongs to S. For e=1,7,29, take all 31 cuts of the order tᵉ mod 31 for t=0,…,30. Find one blue AP₁₃ by interval DP. If one exists, only its 13 vertices need be tried as deletions; otherwise any deletion works.",
    "progress_signal": "Report the exact minimum post-deletion blue path maximum. A value at most 12, together with S, exponent, cut and deleted residue, gives a reproducible counterexample. A larger minimum rules out this finite family, not other orders."
  },
  {
    "idea": "Test for a downward failure at (5,7) on 26=C−1 vertices by exploiting the checked equality R_ord(MC₅,AP₆)=23.",
    "why": "Without a red MC₅, every 23-subset contains a reversed blue AP₆ by reflection. If that path starts v,u, its greatest and least vertices, then u must be the earliest blue predecessor of v: any earlier blue neighbour prepends to the path and makes an ordinary blue AP₇. Thus deleting any three vertices must leave a pair with this global earliest-neighbour property and four surviving vertices strictly between its endpoints.",
    "compute": "Keep all 325 edge colours free. Define Boolean literals p(u,v) exactly for the earliest blue predecessor relation. For each of the 2,600 deleted triples, require at least one surviving p(u,v) with four surviving interior vertices. Add the exact MC₅ and AP₇ avoidance constraints, using these redundant clauses to guide proof-producing SAT.",
    "progress_signal": "A checked contradiction, with the 23-vertex forcing certificate justifying the extra clauses, proves R_ord(MC₅,AP₇)≤26<27. A verified 26-vertex avoider instead excludes downward failure at this pair; it does not refute upward."
  }
]
