{
  "action": "deepen",
  "reason": "Test whether the 14-vertex robber core is impossible at every maximum degree. This would close the (11,14) branch at order 26 and apply at larger orders. The mask search stays small even without a degree bound.",
  "hypothesis": {
    "idea": "None of the 29 resistant cores admits a single robber start compatible with both every split opening and the exits needed when the guard leaves v.",
    "why": "For an attachment x with mask X, park cops at v and x. If every reachable component of H−X is one-cop-win, the third cop captures. Thus |X|≤10 regardless of degree; at size ten its complement must induce C₄, the only connected four-vertex graph requiring two cops.",
    "compute": "For each core and start r, enumerate masks through size nine plus complements of induced C₄s. Recompute pair compatibility without degree caps, retaining r rather than just a win/loss bit. Iteratively delete a mask X if no component reachable after the doubled opening to x passes the earlier two-exit test for every entry i. Test each proposed exit pair with x present, using the confined-game fixed point from the same r; allow distinct exits with identical masks. If any masks remain, enforce degree eleven and assemble eleven attachments for the order-26 branch. Treat survivors only as candidates until the unrestricted game and induced-path checks pass."
  }
}
