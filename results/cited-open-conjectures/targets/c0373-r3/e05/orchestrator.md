{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but n=257 is the first uncertified row, and the window ending at k=67 misses the right shoulder that determined earlier stopping depths. Extending through n=400 should test both sides of the next depth transition if the near-doubling from 98 to 195 persists.",
  "hypothesis": {
    "idea": "Every row for 257≤n≤400 remains nonnegative until it reaches the invariant ratio bound, with the required depth changing from six to seven near n=390.",
    "why": "A missed ratio bound is not a failure of log-concavity. The decisive test is what happens on the next iterate, checking every index rather than assuming the minimum stays on the shoulder.",
    "compute": "Use the factorial-scaled determinant recurrence with initial truncation degree 800 to reconstruct all rows through n=400; check each row sums to n!. For n=257,…,400, apply zero-padded L exactly, recording the minimum A/B for B>0 and its index by integer cross-multiplication. Stop each row only at a negative entry or the exact whole-row invariant bound. If a negative occurs, return n,k,r and the exact parent triple u,v,w certifying v²−uw<0, independently recomputing its input coefficients from the Gessel determinant. Otherwise report the certified depth ranges and the minimizing indices on both sides of any transition."
  }
}
