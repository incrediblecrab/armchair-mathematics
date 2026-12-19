{
  "action": "deepen",
  "reason": "At odd sizes beyond the paper’s reported verification, one exact pair-sum search covers two untested families: symmetric profiles with six jumps and symmetric profiles supported on three reflected pairs. Neither search needs a cutoff on the distance from the center.",
  "hypothesis": {
    "idea": "Test whether three reflected pairs can cancel both surviving odd moments. For six jumps use the jump row N=n−1; for six selected weights use the profile row N=n. For each positive radius t=N−2k define W(t)=t·C(N,k) and V(t)=(W(t),t²W(t)).",
    "why": "Reflection cancels the even moments in both cases. At three radii a<b<c, cancellation of the two odd moments forces the middle term to have the opposite sign, hence V(b)−V(a)=V(c). In particular W(b)>W(a). Since W is unimodal, a must lie before its peak and W(b) must exceed the weight at the smallest positive radius. These are exact pruning rules.",
    "compute": "Start with every prime-admissible odd n from 8193 through 32767. For each row, hash all V(c) modulo 2^61−1, retaining every index in a collision. Enumerate the surviving a<b and look up V(b)−V(a), requiring c>b. For each hit reconstruct the six selected weights or toggle at the six reflected jump positions. Verify the resulting Boolean profile with all four original integer moments; for a survivor report n, its support or jumps, and its highest nonzero forward difference as the exact degree certificate."
  }
}
