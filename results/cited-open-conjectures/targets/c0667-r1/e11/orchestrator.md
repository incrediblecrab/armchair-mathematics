{
  "action": "deepen",
  "reason": "Target orders 61–66. The leading gap estimates predict that C(11,44) first overtakes C(10,46) at n=66 by only about 0.055%. This tests the witnessing-edge screen at a change of minimizer while developing a bound that can scale beyond this block.",
  "hypothesis": {
    "idea": "Every positive-defect cut in this block can be rejected. Supplement the Schur bound with a Perron mass bound that remains valid when the deletion-radius estimate is too weak.",
    "why": "In a limb of radius r>2, let m_p be the squared maximum coordinate of its unit Perron vector, K the number of vertices off the p-to-attachment path, and y their total squared mass. Path edges contribute at most 2(1-y) to the Rayleigh quotient. Orient every other edge away from the path; each off-path vertex is a child exactly once, so Cauchy–Schwarz gives r ≤ 2(1-y)+2√(K m_p y). Minimizing the implied bound over y gives m_p ≥ 2(r-2)/K for 2<r≤4 and m_p ≥ r²/(4K) for r≥4, with no deletion-radius condition.",
    "compute": "Rank-isolate the top two roots of every same-order comet for n=61–66 to certify the crossover rather than assume it. Run the witnessing-edge exhaustion using the stronger available mass bound before path transfer. For each order, record the least certified ratio m₁m₂/[U(U−δ)] among positive-defect buckets with δ<U, together with the bucket attaining it. Resolve survivors by exact resolvents and ranked isolation; nominate a tree only if its gap upper bound beats every comet’s lower bound."
  }
}
