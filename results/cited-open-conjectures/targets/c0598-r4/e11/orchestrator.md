{
  "action": "synth",
  "reason": "A single rooted test can cover both seven-exclusive splits and larger ones. The key is that every move from (v,x,y) to (v,a,b) must admit a reply from the same robber position in the same graph. Testing one pair at a time loses that constraint.",
  "hypothesis": {
    "idea": "The simultaneous reply requirements for all touching exclusive pairs force a three-cop win at k=6, without an upper bound on either side.",
    "why": "Let A and B be the touching exclusives on the x and y sides, and let r be the robber. For every (a,b) in A×B, moving to (v,a,b) keeps the robber in H and covers its entire component of H−(Mₓ∪Mᵧ). A safe reply must therefore be a neighbor of r in Mₓ∪Mᵧ missing both a and b. If ab is a nonedge, v,x,a,r,b,y is an induced C₆ and this move is exactly the cycle pincer. If A is complete to B, only shared vertices can supply these replies.",
    "compute": "Split on whether A is complete to B. Otherwise name a missing pair a,b. In either case name a same-side touching nonneighbor of each endpoint, which exists by the prior covering-vertex test. Leave additional exclusives unbounded. Branch on jointly realizable reply witnesses for the named pairs, allowing witness reuse and rejecting induced P₆s. Rerun rooted deletion after each refinement, allowing exterior replies whenever v is vacated. Only deletion certifies clearance; verify any proposed survivor as an explicit finite graph with the unrestricted fixed point."
  }
}
