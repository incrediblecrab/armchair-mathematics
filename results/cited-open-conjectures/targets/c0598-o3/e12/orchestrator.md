{
  "action": "deepen",
  "reason": "The earlier pair filter requires a hole somewhere outside two cops’ closed neighborhoods. A winning state requires one in the component containing the actual robber. This stronger condition has a bounded witness even when graph order is unrestricted.",
  "hypothesis": {
    "idea": "Neither residual core can realize the component-specific holes required by all its forced robber replies simultaneously.",
    "why": "In a winning state (C;r), park two cops at a,b. The robber is confined to the component K of G−(N[a]∪N[b]) containing r. If K were chordal, the third cop could enter K and win there. Thus K contains an induced C4, C5 or C6. A shortest path in K from r to that hole has at most four edges, since K is P6-free.",
    "compute": "Start with guards 1,3 and robber 5 in each residual core. Encode the hole and its connector, allowing r to lie on the hole. Then impose the same obligation for each guard pair in each recorded alternative-reply state. Use one joint induced graph: allow witnesses to reuse pins or coincide across obligations, and forbid induced P6s across witnesses. UNSAT excludes that core without an order cutoff. For any explicit SAT realization, count induced P6s and run the unrestricted three-cop fixed point; only zero P6s and a surviving robber for every opening certify a counterexample."
  }
}
