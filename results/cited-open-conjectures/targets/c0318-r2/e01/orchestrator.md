{
  "action": "team",
  "reason": "Start with an unrestricted small-polygon search and two structured searches that can reach larger n. A tie with the fixed-ear family is not a counterexample.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small exceptional polygon, an exchange that enlarges a fixed-ear family, and a family defined by a few local chord patterns.",
    "why": "The exchange test is exact. Fix an ear family A and a pairwise-intersecting set S outside A. Let N_A(S) consist of members of A disjoint from at least one member of S. Then (A minus N_A(S)) union S is intersecting and beats A exactly when |S| > |N_A(S)|.",
    "compute": "1. Starting at n=4, enumerate triangulations as internal-chord masks. Join disjoint masks and search for an independent set of size C_{n-3}+1, where C_k is the kth Catalan number. 2. At larger n, group outsiders by their conflict neighborhoods in A and search for intersecting groups S satisfying the strict exchange inequality. 3. Enumerate small collections of noncrossing chord patterns on consecutive vertices such that every two patterns share a chord. Count triangulations containing at least one pattern by inclusion-exclusion: crossing unions contribute zero; noncrossing unions contribute the product of C_{r-2} over regions of size r. Retain only explicit families whose exact count exceeds C_{n-3}."
  }
}
