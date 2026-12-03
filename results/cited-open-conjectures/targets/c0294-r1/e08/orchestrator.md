{
  "action": "deepen",
  "reason": "The anchor argument asks for more than a cycle needs: consecutive anchors need a common outside path, but all k anchors need not share every path. Exploiting this gives a linear upper cutoff in k and, for k=3, would shrink the unresolved range from 10≤r≤639 to 10≤r≤77.",
  "hypothesis": {
    "idea": "Use the offset matching of r disjoint outside transversals with at least 3r²/8 successful anchor incidences. Assign each successful anchor to one closing-path bin on its tuple, using at most four bins per tuple. Call an anchor pair heavy if it shares a bin on at least k distinct tuples.",
    "why": "If the heavy pairs inside one bin contain a path on k distinct anchors, use that bin's tuple to connect the last anchor back to the first. For each of the k−1 heavy pairs along the path, greedily choose a fresh tuple: at most k−1 tuples are forbidden, including the closing tuple. The chosen paths concatenate to an actual k-balanced cycle.",
    "compute": "Verify the four-bin cover and matching count, then apply Erdős–Gallai: absent a cycle, a bin of size d contains at most (k−2)d/2 heavy pairs. Each light pair occurs at most k−1 times, so summing gives Σ d(d−k+1)/2 ≤ (k−1)C(r,2). Pad to 4r bins and use convexity with mean at least 3r/32. In the increasing range this excludes 9r²−352(k−1)r+256(k−1)>0, which holds for k=3 at every r≥78. Compute the exact integer cutoffs for k=3,…,8 using the rounded bin-size bound."
  }
}
