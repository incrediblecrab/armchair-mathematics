{
  "action": "deepen",
  "reason": "The evidence favors the statement, but the reported −89/1000 bound depends on an unverified calculation. A nonpositive bound suffices; reproducing the exact margin is unnecessary.",
  "hypothesis": {
    "idea": "Independently certify Q−k≤0 for k>0 by constructing a table of upper bounds on all continuations of each four-band history.",
    "why": "For each state s, it suffices to check that U(s) dominates every legal ending score and that U(s)≥score(s,t)+U(t) for every legal transition to t. Induction then covers every finite radius without trusting a stabilization count.",
    "compute": "Regenerate the five-layer scores with exact, outward-rounded arithmetic. Check parent and sender reservations, root and terminal cases, and overlapping boundary rules for radii 1–4. Justify the 23|B| saving over the whole sequence, not per layer. Export the score and potential tables; independently check every ending, transition, and root bound for k=1, k=2, and k≥3. If a check fails, retain the offending state. A positive relaxed score is not a counterexample: require an explicit graph, its radius from all eccentricities, and an exact edge-degree sum proving R<rad."
  }
}
