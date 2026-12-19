{
  "action": "deepen",
  "reason": "The evidence favors positivity, but one degree-12 Gram matrix can test an entire batch of source partitions at every slope. That is more informative than testing a fourth subtraction for one target.",
  "hypothesis": {
    "idea": "Test every partition μ of 12 with A=Σarm≤17 and L=Σ(leg+1)≤26, including (5,4,2,1). A negative coefficient at an intermediate k could be hidden by cancellations at k=18.",
    "why": "At k=18, each exponent i+18h uniquely identifies the bidegree (i,h) of Jμ because 0≤i≤17. The normalized degree D=A+18L−12 is at most 473, so reciprocity requires Gram recovery only through degree 236. The Gram matrix is shared across sources.",
    "compute": "Factor the k=18 Schur Gram matrix once in a linear extension of dominance order. Recover each Fμλ using its known diagonal and reciprocity, then decode (1−q)^12 Fμλ into signed layers bᵢₕ. Test k=1,…,17 by exact convolution. For k≥18 write d=jk+r and test the degree-11 binomial convolution by Newton differences, separating fixed r<17 from r≥17 with coordinates (r−17,k−r−1). A negative difference is not a counterexample: escalate only an explicit negative coefficient, verified independently by the Gram equations at its own k."
  }
}
