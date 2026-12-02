{
  "action": "team",
  "reason": "Test three routes in parallel: search small primitive necklaces for a degree drop, target larger necklaces with color-complement symmetry, and derive an exact coefficient certificate for either search. A denominator fitted from one finite orbit is not a certificate for the limit.",
  "hypothesis": {
    "idea": "A primitive necklace may have a factor that cancels in the generating function after summing over the recurrent cycle. Prioritize words whose color complement is a rotation, but keep the small-length search unrestricted.",
    "why": "Primitivity rules out a shorter rotation period of the word; it does not rule out cancellation in the sum of the level counts. Theorem 1.2 makes a candidate cancellation finitely certifiable.",
    "compute": "For n=|P|, enumerate reverse levels from the entire cycle, counting each partition only at its first depth. For a partition with r parts, each distinct part s≥r−1 gives a predecessor: remove s, increment each remaining part, and append s−r+1 ones. Prove a repetition bound sufficient to stabilize these counts through depth 3n, or compute them directly by a proved limit recurrence. Seek A/B with B(0)=1, deg A≤2n and deg B<n. If B H_P−A vanishes through degree 3n, Theorem 1.2 forces equality: after clearing the theorem's denominator, the difference is a polynomial of degree at most 3n."
  }
}
