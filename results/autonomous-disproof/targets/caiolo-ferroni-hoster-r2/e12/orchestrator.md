{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the 58 unresolved free-product triples leave a specific gap: the large-field results do not exclude a collision at a finite field and intermediate block sizes. An exact one-parameter test can cover every size of one block rather than sample a grid.",
  "hypothesis": {
    "idea": "For one unresolved PG(a−1,q) □ (U_{s,n} ⊕ U_{h,m}) triple, Γ acquires a nonreal pair over a finite interval of m containing an integer.",
    "why": "At fixed q and n, the flat recurrence expresses the coefficients of Γ in the binomial basis in m. The real-root count can change only at exceptional parameter values, so even a narrow interval is detectable.",
    "compute": "Start with q=3,5,7,9 and n−s=1,2,4,8, testing both block orders. Compute Γ(t;m) exactly. First try to certify alternating separator signs for all integers m>h. On unresolved slices, take the square-free part in t over Q(m) and isolate the real zeros in m of its discriminant, leading coefficient, and any exceptional specialization factors. Sturm-test one integer per resulting interval that contains an integer, and test exceptional integers directly on the original Γ. For any hit, report the full parameter tuple and independently reconstruct H* by dual-kernel inversion, giving its square-free degree and whole-line Sturm count."
  }
}
