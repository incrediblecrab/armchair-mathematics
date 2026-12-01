# Leads from the first discovery queue

State on November 30, 2026, 6:30 PM, for the first 50 conjectures in `queue.json` (math.CO papers posted October 1 to November 30, 2026). Nothing here is a published result. A lead moves to the public repository only after a person has read the paper's exact statement and checked the witness, per `docs/process.md`.

How each claim was screened: an exact search on GitHub Actions (`discovery/kill/<n>/verdict.json`), an independent checker written by a separate GPT-6.2 Astra call from the extracted statement and witness alone (`verify/verdict.json`), and three separate Astra calls that read the whole paper (`audit/astra-*.md`, summarised in `AUDIT.md`). All of these use the same model, so their errors can be correlated; the checker and the search share the extracted statement.

## Verified by hand against the rendered paper

- **#17, arXiv:2611.22824v1 (posted November 17, 2026), Conjecture 1.7.** The conjecture, read from the rendered page 3: for positive integers k ≤ d < n and a connected n-vertex graph G, if θ₊ ≥ ⌊(k−3)/4⌋·(n−1)/d + (1 − ⌊(k−3)/4⌋/d)·(n−1)⌊(k−3)/4⌋/(⌊(k−3)/4⌋ + d(d−1)) + 2, where θ₊ counts vertices of degree at least d, then G contains a path on k+1 vertices. The search's witness is K₄,₉ with n = 13, d = k = 9: θ₊ = 4 exceeds the threshold 254/73, and the longest path has 9 vertices, not 10. Recomputed independently (exact fractions, exhaustive path search). The failure is not confined to k = d (the case the paper's Theorem 1.8 treats separately): K₍⌊(k−1)/2⌋, k+1₎ with d = k+1 refutes it for every k from 9 to 29 checked, starting with K₄,₁₀ at k = 9. Only version 1 exists on arXiv.
- **#34, arXiv:2611.12751v1, Conjecture 5.5 ("Weak k-booleanness is a pattern avoidance condition").** The rendered page 8 defines a permutation as weak k-boolean "if some reduced word for it uses each simple transposition at most k times"; the paper proves the claim for k ≤ 2. The witness w = 5 6 4 3 7 11 10 9 8 2 1 in S₁₁ has a reduced word of length 30 using each of the ten generators exactly three times (replayed independently). Deleting the entry 7 leaves the pattern 5 6 4 3 10 9 8 7 2 1 with 28 inversions, but nine generators used at most three times give at most 27. So weak 3-booleanness is not closed under taking patterns and cannot be a pattern-avoidance condition.

## Calibration of the automated screens (December 1, 2026)

After all three sweeps, 119 claims went through every automated screen: the search, an independent checker, three paper audits (AUDIT.md), three red-team calls (REDTEAM.md) and a checker written from the paper alone (PAPERCHECK.md). 62 passed the checker and the audits, 57 survived the red team, and 59 of the 62 were confirmed by the paper-grounded check. Those rates are too high to be believed, so a sample was checked by hand against the papers:

- #17 (arXiv:2611.22824v1, Conjecture 1.7) and #34 (arXiv:2611.12751v1, Conjecture 5.5): hold, as above. Both also pass every automated screen.
- #256 (arXiv:2611.07290v1, Conjecture 5.1, existence of a k-uniform hypergraph F with ex(n,F) = Θ(n^(k−r)) for each rational r): not a valid refutation. The statement is existential over all hypergraphs and cannot be refuted by a finite computation; the "witness" is an argument about two host constructions, which the paper-grounded checker accepted.
- #57 (arXiv:2610.24758v1, Conjecture 2, single-track Gray codes for prime n): a degenerate edge case at n = 2, where the authors evidently mean odd primes; even read literally, the claimed obstruction looks wrong, since Q₂ is itself a 4-cycle.
- #52 (arXiv:2610.34300v1, Conjecture 23): unresolved; it also uses the smallest case (k = 2) and depends on the paper's definition of the capture point.

So far 2 of 5 hand-checked claims hold. The automated screens share one model and pass both edge-case exploits and non-computational "witnesses"; their counts are not results. Only claims checked by hand are listed as leads.

The triage (TRIAGE.md) reproduces all five hand checks: #17 and #34 pass, #52 and #57 are flagged degenerate, #256 is flagged non-universal and not computed. Its shortlist, awaiting checks by hand, is #10, #41, #55, #60, #68, #115, #116, #120, #128, #148, #155, #167, #171, #196, #265 and #281 (with #17 and #34). The most concrete are #55 (arXiv:2610.29291, Conjecture 6.1, Latin tableau counts 64 < 88), #120 (arXiv:2610.01796, two cubic graphs of order 18 with γ₁,₂ = 12 > 11 = c_ind), #128 (arXiv:2611.08071, Question 9.3, diameter 5 above the Hirsch bound 4), #60 (arXiv:2610.19249, Problem 7.2) and #116 (arXiv:2610.18235, Chen's Conjecture 1.4). #265 (arXiv:2611.02749, Conjecture 1.2, the N!/2 setting) targets a deep problem and needs the most scrutiny. None of these is a result until checked.

## Screened, not yet checked by hand

Unanimous `genuine` from all three audits, with the checker confirming: #4 (arXiv:2611.08071, Question 9.1), #41 (arXiv:2611.01172, §9 open question), #14 (arXiv:2611.37903, Open problem 3; two of three audits call the extraction faithful), #7, #24, #26, #36, #38 (audits call the extraction not faithful, so these may answer a different question than the paper's). #25 (arXiv:2611.21979, Question 7.5, adjacency branch) is suspect: its witness eigenvector (b, 0, −a) still has pairwise distinct coordinates, so it refutes the theorem's analogue only if that analogue also requires nonzero coordinates.

Checkers written but not yet run on Actions: #10, #27, #43, #47.

## Screened out

- Already known (the paper or its source records the case, all three audits): #1, #2, #39, #40, #43.
- Misformalized: #37 (all three audits), #45 (one misformalized, two unclear).
- Rejected or unclear: #42 (the checker rejects the witness).
- The search errored: one conjecture; the other 27 searches found nothing in their range and get a second, construction-based search (`kill/<n>/round2/`) built from related recent papers.
