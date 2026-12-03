{
  "action": "team",
  "reason": "Split the last open case at (k,n)=(3,12) by the heavy-edge count h. Each worker can reuse its forest classes across all relevant light blocks. An exact cut test on six-element subsets checks whether one completion realizes every heavy-arc witness.",
  "hypothesis": {
    "idea": "Test (x,y,p)=(6,6,0) in three parallel searches: h=9 with ℓ=3; h=10 with ℓ=3,4; and h=11 with ℓ=3,4,5. These exhaust the balanced frontier.",
    "why": "For nonempty Y-row set I and X-column set J, put U=X_rows∖N_P^-(J) and W=Y_cols∖N_Q^+(I). Define c(I,J)=|N_P^-(J)|−|J|+|N_Q^+(I)|−|I|+ν(F[U,W]), where ν is matching number. The largest rectangle extending I,J without crossing P,F,Q has side sizes totaling 12−c: the only remaining conflicts are F[U,W], removed by a minimum vertex cover. Thus an empty H[I,J] requires c≥3 for connectivity; a singleton H[I,J]={e} with c≤2 witnesses criticality of e.",
    "compute": "Enumerate H forests and F shapes up to independent bipartition-preserving relabelings, retaining all degree-feasible P,Q with perfect matchings. First check expansion on every nonempty subset of X rows and, dually, Y columns; this covers cuts with I or J empty. For the same P,Q enforce c≥3 on every empty H mask and require a singleton witness for every heavy arc. Report exclusions only for exhausted classes. For any survivor, reconstruct the arc list and independently verify all degree pairs, connectivity after every deletion of at most two vertices, and an explicit separator for each deleted arc."
  }
}
