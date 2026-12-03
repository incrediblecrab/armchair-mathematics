{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Test whether the entire infinite range n≥520 can be certified for each short index m, starting at the first open case m=18. This uses the known branching bounds without assuming that the three observed monotonicities persist beyond row 520.",
  "hypothesis": {
    "idea": "Use lower bounds on adjacent width ratios to show that positive large-width splits compensate for negative small-width splits uniformly in n.",
    "why": "Fix N=520 and t−1≤N. Set b₁=1 and b_{j+1}=b_j(N−j)/(j+1)². The proved width bound implies h_j(n)/b_j is nondecreasing in j for every n≥N. Put s=m−1, L_j=max(2j−1,(N+1)j²/(N+j²)), and c_j=h_{t−j}(s)L_j−Q_s(t−j). Since R_n(j)≥L_j, the target coefficient is at least Σ c_j h_j(n). By summation by parts this is nonnegative if every suffix Σ_{j=k}^{t−1} c_j b_j is nonnegative.",
    "compute": "With exact rationals, test m=18,…,262 and every still-open degree 22≤t≤2m−4; throughout this range t−1≤520. Report the largest uninterrupted range of m certified for all n. At the first failed suffix, compute the actual coefficient at n=520 from row 521. A negative suffix only identifies a loose bound; a counterexample requires the full ordered convolution A<B."
  }
}
