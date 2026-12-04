{
  "action": "deepen",
  "reason": "Test (7,5) at N=26. The 25-vertex witness is close, but no insertion can extend it unchanged: it has 69 blue edges, a new vertex needs at least 5 blue neighbours, and three peels cap the total at 25+24+23=72. At least two old blue edges must be recoloured.",
  "hypothesis": {
    "idea": "Search for a 26-vertex witness using the forced structure of vertices of blue degree 5, without fixing any witness edges.",
    "why": "Read the red neighbours of v clockwise starting just after v. A red increasing path on six of them closes through v to form a red MC₇. Thus longest-path ranks partition the red neighbours into at most five blue cliques, each of size at most four. Consequently every blue degree is at least 5. With m≤72 blue edges, total degree excess above 5 is 2m−130≤14, so at least 12 vertices have degree exactly 5. At each of those vertices the five rank classes must all be blue K₄s.",
    "compute": "Split the unrestricted search by m=65,…,72. Encode the cyclic rank constraints alongside the exact forbidden-copy clauses; use the 25-vertex witness only for phase hints. For a satisfying assignment, output the colouring and independently count red MC₇s on all 657800 seven-subsets and blue AP₅s on all 65780 five-subsets. If every branch is UNSAT, check each refutation before concluding R_ord(MC₇,AP₅)=26."
  }
}
