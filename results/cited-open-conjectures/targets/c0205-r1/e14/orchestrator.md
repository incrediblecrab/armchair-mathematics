{
  "action": "synth",
  "reason": "No counterexample has emerged. The exclusions favor a simultaneous (k,k) vertex at small orders, but do not settle the higher-k analogue. One final search can target all three remaining profiles at (k,n,h)=(3,15,12) without assuming away mixed cuts.",
  "hypothesis": {
    "idea": "Extend the two-sided search to t=4: in every mixed witness, U=L∩X and W=R∩Y determine the entire separator.",
    "why": "Let a count interface arcs leaving U and b count those entering W. No U→W arc exists because the sole L→R arc is heavy, so a+b≤4. Strong 3-connectivity gives 3≤|S∩X|+a and 3≤|S∩Y|+b. Since |S|=2, equality holds throughout. Thus S∩X is exactly the out-neighborhood of U within X, and S∩Y is exactly the in-neighborhood of W within Y.",
    "compute": "Use the existing pure-cut join for the two t=3 profiles. For (x,y,t)=(7,8,4), retain pure cuts and enumerate nonempty U,W for each interface type. Recover S from the two interior neighborhoods; keep mixed cuts with |S|=2 and exactly one L→R arc. Require every heavy arc to have a witness in the same digraph. For any hit, output adjacency rows, degree pairs, all 121 vertex-deletion checks, and a separator for each heavy arc."
  }
}
