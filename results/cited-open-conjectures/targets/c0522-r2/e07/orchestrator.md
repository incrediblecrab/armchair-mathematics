{
  "action": "deepen",
  "reason": "At (ν,k)=(26,8), every vertex must be an endpoint of a hole in a 3×7 or 5×5 rectangle in the complement. This forces at least 13 distinct rectangles and gives a stronger search constraint than planting one obstruction and testing completions.",
  "hypothesis": {
    "idea": "Test whether these rectangles can cover all 26 vertices while H remains free of ten-vertex Tutte obstructions and adding each missing edge creates one.",
    "why": "Fix v in H, let d=d_H(v)≤7, and let t count edges inside N_H(v). Let b count nonneighbors y for which adding vy has a nonempty-barrier witness. Each such pair has at least two common neighbors; if exactly two, they must be adjacent. At most 5t pairs can use the latter case: each edge inside N_H(v) has at most five common neighbors besides v. The sum of codegrees over all nonneighbors of v is at most 6d−2t. Hence 2b≤6d−2t and 3b−5t≤6d−2t, giving b≤floor(5d/2). Thus at least 25−d−floor(5d/2) missing edges at v require an empty barrier: at least one if d=7, and at least four if d=6. Each must be the unique hole of a 3×7 or 5×5 rectangle.",
    "compute": "Branch on the two rectangle shapes at a minimum-degree vertex, up to relabeling. Enforce the degree-dependent rectangle quota at every vertex; do not assume the holes form a perfect matching. Reject full Tutte obstructions and require a rooted obstruction for every remaining missing edge. For any solution, output G and verify P(S)>0 for every ten-set and, for each edge xy, exhibit a ten-set S with P(S)=P(S−{x,y})>0 and P(Sᶜ)>0. Report an exclusion only for branches exhausted exactly."
  }
}
