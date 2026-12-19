{
  "action": "swarm",
  "reason": "Start with odd slack n-p-q: the best product has exactly the same measure as on n-1 coordinates. This gives a precise target for a construction that uses the extra coordinate conditionally rather than leaving it free.",
  "hypothesis": {
    "idea": "Use different families in the 0- and 1-slices of the extra coordinate. The 0-slice needs only (p,q-1) internally, the 1-slice needs only (p-1,q), and cross-slice pairs must satisfy (p,q) on the remaining coordinates.",
    "why": "Copying the same optimal product into both slices attains the benchmark. The two distinct internal relaxations might permit an asymmetric exchange with a net gain of even one set.",
    "compute": "In parallel, search small cases by maximum independent set on admissible masks, test two-slice families defined by block-count thresholds, and search for profitable exchanges around optimal products. Use the exact product count P=max_{p≤m≤n-q} D(m,p)D(n-m,q), where the cube diametric theorem gives D(m,t)=sum_{i=0}^r binom(m,i) for m-t=2r and D(m,t)=2 sum_{i=0}^r binom(m-1,i) for m-t=2r+1; both bounds are attained by upper tails, with one free coordinate in the odd case. Retain only an explicit family of size greater than P, checking minimum intersection and maximum union over all pairs including self-pairs."
  }
}
