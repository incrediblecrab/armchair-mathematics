{
  "action": "team",
  "reason": "At k=3, exactly three degree profiles remain at order 11 up to reversal. All require a heavy tree, but their private-cut restrictions differ. Assign one profile to each search.",
  "hypothesis": {
    "idea": "Test (x,y,p;q,h)=(4,7,0;3,10), (5,6,0;4,10), and (5,5,1;2,11). Seek one compatible private cut per heavy arc before completing the light arcs.",
    "why": "In the first profile every heavy witness has P⊆Y. In the second, allow mixed shores: four forward arcs need not be exhausted by three paths. In the third, three disjoint paths from any a∈X to b∈Y must use exactly one resource each: one of the two forward arcs or the sole gateway. Such paths use no heavy arc, so a heavy witness cannot have both P∩X and Q∩Y nonempty.",
    "compute": "Enumerate heavy trees up to part-preserving isomorphism, marking the gateway’s tail and head copies in the third profile. For each forward set and heavy arc e, list cuts with |S|=2 where e is the only fixed arc crossing P→Q. Selecting a witness forbids every remaining light arc across its cut; prune as soon as the accumulated prohibitions make the degree constraints infeasible. For any survivor, output its adjacency rows, verify strong connectivity for all 67 deletion sets of size at most two, and give a private cut for every arc. Report a profile as excluded only if its search finishes."
  }
}
