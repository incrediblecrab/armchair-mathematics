{
  "action": "team",
  "reason": "Split the three remaining order-14 profiles across independent searches. A shared-neighbor constraint can prune witness allocations before vertex pairing, especially when several companion rows must fit in six columns.",
  "hypothesis": {
    "idea": "For any row set X with column union O, a row r in X has at most |O|−|supp(r)| heavy columns shared with another row of X. The transposed bound also holds.",
    "why": "For a shared heavy pivot rc, choose another row t in X containing c. Its witness must contain a column other than c hit by t: otherwise adding t to the witness rows and dropping c gives a forbidden zero rectangle. That column lies in O outside supp(r), and witnesses for distinct pivots of r spend disjoint zeros there. In particular, three sum-five slack companions cannot fit in six columns of which exactly two are slack. Each misses one column; equal misses give identical supports sharing a heavy pivot. Two rows missing tight columns give a heavy 4-cycle. Thus exactly one misses a tight column, but both its heavy columns are shared despite its having only one available zero.",
    "compute": "Assign one search each to (d,q)=(7,3),(7,4),(8,3), all with n=14, k=3, p=0. Generate heavy forests and witness allocations together, applying the bound on both sides to each proposed companion set. Retain orbit counts and distinguish exhausted branches from timeouts. For any survivor, output the arc list, degree pairs, intact connectivity checks for every deletion of at most two vertices, and a two-vertex blocker for every arc."
  }
}
