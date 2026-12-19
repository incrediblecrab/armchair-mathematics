{
  "action": "team",
  "reason": "Run three complementary searches: exhaust all 823,065 unlabeled trees of order 20; compare the full specialization across all 1,697,403 balanced order-22 attachments without grouping by halves; and test the branch exchange below, which reaches larger trees without enumerating them.",
  "hypothesis": {
    "idea": "Join rooted hosts A and B by an edge. Attach branch H to A and K to B, then exchange H and K. Distinct branches could compensate for one another even though no tested single-branch move preserved the specialization.",
    "why": "Using the log’s root-join invariant J, the specialization difference is exactly J(A,H)J(B,K)−J(A,K)J(B,H): removing the constraint that the host roots have different colors adds identical equal-color terms to both trees.",
    "compute": "For each distinct unordered pair H,K of rooted branches of orders 1–5, bucket hosts A of orders 1–17 by [J(A,H):J(A,K)] modulo a prime. Handle zero vectors separately so no candidate is discarded by division. Retest tied pairs at an independent evaluation. In all three searches, certify any surviving collision with explicit edge lists, distinct canonical tree encodings, and identical exact polynomials D_n S_T."
  }
}
