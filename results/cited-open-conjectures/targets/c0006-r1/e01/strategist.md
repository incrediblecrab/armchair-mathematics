[
  {
    "idea": "Test whether the ceiling is one too high for even ℓ. Start with (k,ℓ)=(5,6) on 22 vertices and (4,8) on 24 vertices.",
    "why": "These are exactly one vertex below the conjectured thresholds, 23 and 25. For even ℓ the ordered and reflective predictions differ by one, and the paper gives no general construction attaining the ordered lower bound.",
    "compute": "Use unrestricted SAT with one bit per edge. On each sorted k-subset require a blue consecutive edge or a blue first-to-last edge. On each sorted ℓ-subset require a red edge along the traversal smallest, largest, second-smallest, second-largest, and so on. Do not forbid the reflected path. Save and independently check an UNSAT proof.",
    "progress_signal": "A checked UNSAT proof gives R_ord≤22 or R_ord≤24, respectively, and disproves the formula. A satisfying colouring at this size rules out only this downward failure."
  },
  {
    "idea": "For k=3, search for a counterexample made of unequal consecutive blue cliques. Try 12 blocks totalling 48 vertices against AP_20, then 17 blocks totalling 68 against AP_28.",
    "why": "A triangle-free red graph on the blocks guarantees no red MC_3 after expansion. Equal block sizes let a blue alternating path expand by the same factor; unequal sizes can exhaust one side of its zigzag early. Both proposed totals are exactly the conjectured thresholds.",
    "compute": "Search jointly over triangle-free red block graphs and block sizes 1 through 7 with the stated total. Give each block pair its graph colour. On each expansion, find the longest blue AP by interval DP: start at a blue edge from left to right, then move the left and right endpoints strictly inward in alternation. For each forbidden path found, require some used block to be smaller than its used multiplicity or some traversed block pair to be red.",
    "progress_signal": "Output the ordered block sizes and red block pairs. Zero red block triangles and an independently recomputed maximum blue AP of at most 19 or 27, respectively, certify a counterexample."
  },
  {
    "idea": "Search for a colouring periodic in the left endpoint but not in edge length: for i<j use a bit T[i mod p,j−i]. Try p=2,3 at (k,ℓ,N)=(6,6,28) and (7,6,33).",
    "why": "In a length-only colouring, any ℓ−1 distinct blue lengths realize AP_ℓ: start with the longest span and shorten it alternately from the left and right. Residue dependence can break that realization without turning an entire length red and creating a red cycle.",
    "compute": "Search the table bits by SAT, adding clauses from concrete forbidden copies. Detect a red MC_k by computing increasing red reachability in exactly k−1 steps and testing for a red edge between the same endpoints. Detect blue paths by inward interval DP. Use ordinary differences, not cyclic distances.",
    "progress_signal": "A table at either stated N with zero red closures and no blue AP_6 is an explicit counterexample. An UNSAT result excludes only that period and parameter pair; a timeout is inconclusive."
  }
]
