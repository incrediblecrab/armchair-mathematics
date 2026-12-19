{
  "action": "team",
  "reason": "Split the ten remaining (k,n)=(3,15) zero-remainder profiles into three disjoint searches: q=8 with ℓ=3; q=8 with ℓ=4 or 5; and q=9 or 10. A two-vertex shore consumes a scarce reciprocal pair, giving all three searches a joint pruning rule before SAT.",
  "hypothesis": {
    "idea": "Some heavy forests that pass individual cut tests cannot supply enough distinct two-vertex shores at crowded heads or tails.",
    "why": "For a heavy arc u→v with witness X={u,a}, simplicity and |S|=2 force N⁺(u)={a,v}∪S and N⁺(a)={u}∪S: u has outdegree at least four, and a needs three exits without crossing to Y. Thus a∈P, a→u is light, and u→a is heavy. In any one completion the pair (u,a) can pay for only one such witness, since {v}=N⁺(u)∖({a}∪N⁺(a)). If the light arcs form a matching, S⊆P, so u must have heavy degree four. In particular, at q=10 every Q has heavy degree at most two, and every X shore costs at least three vertices. The reverse rule holds for Y.",
    "compute": "At each heavy head v of degree d, let C=14−(d⁻(v)−d) be its common-head packing cap. At least max(0,3d−C) incoming heavy arcs need two-vertex X shores. Test these demands jointly by assigning eligible reciprocal pairs without reuse on the X side; run the dual test separately on the Y side. Where degrees are not fixed, use the largest feasible C for pruning. For survivors, enforce the neighborhood equalities and all witnesses on one adjacency. Verify any resulting object by replaying every deletion of at most two vertices and recording a sole-crossing cut for every arc."
  }
}
