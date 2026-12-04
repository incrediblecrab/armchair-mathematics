{
  "action": "deepen",
  "reason": "At (8,6), an avoiding colouring on 38 vertices would refute the conjecture. The degree bounds force two adjacent full-degree anchors in one of just 19 prescribed pairs, giving an exhaustive search without fixing any band edges.",
  "hypothesis": {
    "idea": "Search at (8,6,38) using both anchors’ red-neighbourhood ranks simultaneously. Leave the edge between the anchors free.",
    "why": "Red degree is at most 30, so blue degree is at least 7. AP₆ avoidance permits at most 37+36+35+34=142 blue edges, hence total blue degree above 7 is at most 2·142−7·38=18. At least 20 vertices therefore have red degree 30, so some pair (2s−1,2s) consists of two such vertices. In cyclic order after either anchor, its 30 red neighbours must occupy six path ranks of exactly five vertices each: a seventh rank closes a red MC₈, and six vertices of one rank form a blue clique.",
    "compute": "Run the 19 anchor-pair branches with unrestricted edge variables. In each neighbourhood require ranks to increase along every forward red edge; impose the global MC₈ and AP₆ exclusions as well. For any satisfying mask, independently count increasing 8-tuples with red consecutive and closing edges and increasing 6-tuples a<b<c<d<e<f with af,fb,be,ec,cd blue. Report the mask only if both counts are zero; checked UNSAT in all branches rules out an upward counterexample at this pair."
  }
}
