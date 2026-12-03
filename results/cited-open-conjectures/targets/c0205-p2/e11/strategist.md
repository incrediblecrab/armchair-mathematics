[
  {
    "idea": "Use duplicate high rows to certify a heavy leaf rather than treating them only as wasted capacity. Test k=3 at (m,r,s,p,ℓ,h)=(18,9,9,0,3,12).",
    "why": "In B=I+A, give two high rows the same five low columns T. Give a third row x four columns of T and one high column c. The three rows against all 13 columns outside T contain exactly xc, and 3+13=18−2: this is an exact witness. The twins share no high neighbor, so the duplicate-row obstruction does not forbid them.",
    "compute": "Plant this pattern and its transpose at distinct leaves. For a first bounded run, take the heavy forest to be four isolates and two seven-vertex trees, each with arms of lengths 1,2,3 from its center, with opposite shore colorings. Mark the length-two leaf in each. Solve for the mixed blocks and three low-low entries, requiring a perfect matching using only mixed entries. Encode rectangles for the other ten heavy edges and reject failed Hall expansions by bitset subset scans.",
    "progress_signal": "Count how many of the 12 heavy edges have witnesses in one expanding matrix with one compatible matching. At 12, output the contracted arcs, check all 172 deletion sets, and give a unique-crossing partition for every arc."
  },
  {
    "idea": "Search for a 3-connected counterexample with an ordering having exactly six backward arcs but irregular forward arcs.",
    "why": "The first three vertices need at least 3+2+1 backward arcs entering them; the last three need at least 3+2+1 leaving them. Attaining both bounds forces the backward arcs n→{1,2,3}, n−1→{1,2}, n−2→1. All six are degree-critical. Unlike the three-disjoint-return case, these six low-out to low-in arcs allow witnesses with low vertices on both sides.",
    "compute": "On vertices 1 through n, fix those six arcs and allow each forward arc i→j independently when j−i≤5. Start at n=18, then try n=20 or width 6. Impose both semidegrees ≥3 and forbid (3,3). For each selected heavy arc xy, encode a partition with x in L, y in R, two vertices in S, and no other selected L→R arc. Add connectivity cuts whenever a deletion test fails.",
    "progress_signal": "A useful negative result is an UNSAT certificate for a stated (n,width), not a timeout. A positive result must include the forward-arc list, reachability for every deletion set of size at most two, and individual arc witnesses."
  },
  {
    "idea": "At k=4, join a 12-vertex digraph to its converse across an eight-arc cut, with no identified vertices. Make all eight interface arcs heavy and critical by construction.",
    "why": "Use six vertices P of final degree (out,in)=(5,4) and six Q of degree (4,5) in the first half. Four distinct P vertices send arcs across; four distinct Q vertices receive arcs from across. In either direction, deleting the other three interface tails certifies the chosen arc. If exactly four internal Q→P arcs form a matching, degree balance on P forces exactly six internal P→Q arcs. Those six and their converse copies are the only heavy arcs still needing witnesses.",
    "compute": "Use Boolean variables for the internal arcs of one half and reverse them in the other. Wire the four outgoing ports to their counterparts by one permutation and the four incoming ports by another. Start with identity/identity and identity/4-cycle as separate runs. Require the stated final degrees, the four-edge internal matching, and separator witnesses for the 12 internal heavy arcs. Test connectivity on the joined graph, not on either half in isolation.",
    "progress_signal": "Measure how many of the 12 internal heavy arcs are simultaneously critical after the joined graph passes all 2,325 deletion sets. A score of 12 gives a candidate reproducible from one internal arc list and two permutations; emit a partition for every arc before accepting it."
  }
]
