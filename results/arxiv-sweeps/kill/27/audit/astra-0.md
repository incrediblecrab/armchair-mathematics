{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Question 2.19 Let G ⩽ Sym(n) be transitive with n > 1. Does G have a derangement of prime or prime-squared order?",
  "reason": "The extraction preserves the hypotheses and orders in Question 2.19: transitivity means “a unique orbit” (§1.1), and a derangement is “a permutation with no fixed points” (§2.1). The lead-in to Question 2.19 calls it “a tempting question, which no known example of an elusive group has yet refuted.” The multiplier cycles the D direction tuples and translations vary all offsets independently, giving a transitive action of finite degree n = D·∏q > 1; the action is faithful because fixing every line in two nonparallel directions fixes every point of a plane. In the 5-plane the successive slopes are 0, 3, 4, ∞, 1, 2, so translation by (1,0) has order 5 and fixes exactly n/6 tuples, matching the visible count prefix. For multiplier order L, the condition r² ∣ L/D for every prime r ∣ D puts the linear part of every element of order p or p² in ⟨h^D⟩, which acts by scalars on each plane; the printed numbers give v₅(L/D) = 2, for example. A scalar other than 1 followed by a translation fixes a line in every direction, while a nonzero pure translation can occur only in the single plane q = p; its direction, if needed, selects a common index j, so on the claimed arithmetic every such element fixes a tuple.",
  "check_next": "The class table is truncated and no checker verdict is supplied. Independently certify that the q are distinct primes, compute L as the lcm of the matrix orders, and check that each M_q has projective order q+1; since (1,0) and M_q(1,0) are independent, this certifies that every direction occurs. Recompute D = lcm(q+1) and n = D·∏q, then test r² ∣ L/D for every prime r ∣ D. If that last test fails, h^(L/gcd(L,r²)) is itself a derangement of order r or r²."
}
