{
  "action": "deepen",
  "reason": "On 25 vertices, the 210-edge cases attain the AP₆ density bound exactly, and the 211-edge cases miss it by just one. That forces ordered edges at almost every peeling step, a constraint not captured by the root-mask profiles.",
  "hypothesis": {
    "idea": "Test whether the remaining degree-17 templates admit an order by branching on the missing peeling slots rather than on individual edge colours.",
    "why": "In the four successive peeling rounds, the numbers of eligible slots are 24, 23, 22 and 21. Every blue edge of an AP₆-free graph is removed, so exactly e_red−210 of the 90 slots are empty. At 211 red edges there is just one empty slot to locate; at 210 every slot must be occupied.",
    "compute": "Start with templates 7, 11 and 15 at 211, then the eight minimum-root cases at 210. Enforce AP₆ avoidance exactly, not just peelability: let U_b be the largest f with blue bf and af for some a<b<f with b<f, requiring a<b; let S_e be the largest c with blue ce and cd for some c<d<e. Use 0 for an empty maximum. A blue middle edge be completes an AP₆ iff U_b>e and S_e>b, giving the traversal a,f,b,e,c,d. Encode these maxima by cumulative ORs. Return a mask checked on all subsets or checkable UNSAT proofs labelled by branch; a degree-17 exclusion alone does not settle degree 18."
  }
}
