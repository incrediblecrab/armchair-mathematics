[
  {
    "idea": "At (3,13), repair the 30-vertex near miss by changing edges rather than reordering its fixed triangle-free host.",
    "why": "The logged word has only 53 blue AP₁₃ copies. It also has 261 blue edges against a capacity of 264: if A is the set changed from blue to red and D the set changed from red to blue, every successful repair satisfies |D| ≤ |A|+3. This limits the cost of destroying triangles created by A.",
    "compute": "Use the logged word and difference rule as the baseline. Require A to hit each of the 53 original paths, impose all red-triangle exclusions, and try |A| ≤ 4, 6, 8 with the net-change bound. For each candidate, find any surviving blue AP₁₃ by outside-in DP and add its blocking clause. Allow nonminimal hitting sets: an extra red edge may be needed to block a path created by D.",
    "progress_signal": "A repair list (A,D) with independently verified counts of zero red triangles and zero blue AP₁₃s refutes at C=30. Checked UNSAT at radius 8 instead proves that every repair needs at least nine originally blue edges changed to red."
  },
  {
    "idea": "At (9,6), join two copies of the 22-vertex (5,6) witness across a cut, deleting one vertex to reach C=43.",
    "why": "With both halves fixed, each red MC₉ crossing the cut consists of one increasing red path in each half and exactly two crossing edges. Thus red avoidance imposes only binary exclusions on the 21×22 crossing-edge variables; the crossing colours need not follow a block or distance rule.",
    "compute": "Try each of the 22 deletions in the shortened copy, in both left/right placements. First reject any half containing MC₉ in red or AP₆ in blue. Tabulate red path endpoint pairs by exact vertex count, including singletons. For paths a…b on the left and c…d on the right whose counts sum to nine, forbid bc and ad from both being red. Solve these clauses together with blue AP₆ exclusions, adding the latter from actual paths as needed.",
    "progress_signal": "A deletion index, placement and 462 crossing bits specify the full candidate. Verify zero red MC₉s and zero blue AP₆s by exact path counts. Exhausting the 44 placements without a model excludes this join family only."
  },
  {
    "idea": "Test for a downward failure at (6,7) on 32=C−1 vertices using two forced, vertex-disjoint red MC₅s.",
    "why": "Since Rord(MC₅,AP₇)=27, an AP₇-free colouring has a red MC₅ in its first 27 vertices. Removing those five leaves exactly 27 vertices, forcing a second disjoint MC₅. For either cycle, any outside vertex in the cyclic gap between successive cycle vertices must be blue to at least one of them: otherwise inserting it gives a red MC₆.",
    "compute": "Use 496 edge bits and two disjoint sets of five marked positions, the first confined to [27]. Require red edges between successive marks of each set, including last to first, and impose the gap clauses above. Leave the marks' interleaving free and keep the original linear order for blue. Encode full MC₆ and AP₇ avoidance by exact-length path DP; the gap clauses alone do not exclude every MC₆. Run proof-producing SAT on the combined formula.",
    "progress_signal": "A checked UNSAT proof gives Rord(MC₆,AP₇) ≤ 32 < 33 because the marks were forced, not a template assumption. A verified 32-vertex avoider instead rules out downward failure at this pair without deciding the upper bound."
  }
]
