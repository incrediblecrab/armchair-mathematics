{
  "action": "deepen",
  "reason": "At (4,9), a colouring on 28 vertices would refute the conjecture. The failed blow-ups fixed their old interfaces; searching four consecutive blue cliques with unrestricted interfaces tests a strictly different construction. There are only 35 ordered size profiles.",
  "hypothesis": {
    "idea": "Search for a witness on [28] with consecutive blue cliques A,B,C,D of sizes 8−e₁,…,8−e₄, where the nonnegative deficits sum to 4.",
    "why": "A red MC₄ must use one vertex from each block. Thus AC and BD may be made entirely red. Once AB, BC and CD are chosen, make ad blue exactly when there is a red path a–b–c–d. Those blue edges are forced; making every other AD edge red cannot create a red MC₄ and can only destroy blue paths. This leaves just three free interfaces without losing any witness in the family.",
    "compute": "Test all 35 profiles without identifying reflections. Encode the red path condition by Boolean matrix multiplication and forbid the stated orientation of blue AP₉. For any solution, output its full edge string and independently count red MC₄ and blue AP₉ over all 20,475 four-subsets and 6,906,900 nine-subsets. If every profile is UNSAT, rule out only this four-block family."
  }
}
