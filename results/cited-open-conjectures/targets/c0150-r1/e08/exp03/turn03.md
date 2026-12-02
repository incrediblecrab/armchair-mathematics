REPORT:

No counterexample. Among all 205,004 nonisomorphic trees of orders 1–18, exactly 105 pairs had equal two-spin Ising polynomials. All four inequivalent fork rootings preserved Ising equality, but **all 420 lifted pairs had different stable principal specializations**. This rules out the proposed construction for these seeds, not Conjecture 2.11 in general.

The first Ising-equal pair occurred at order 11. The pair counts at orders 11–18 were `1, 2, 1, 7, 4, 18, 26, 46`. Every tie from the two modular screens was verified by integer two-spin DP. Of the 420 lifted pairs, 146 also agreed on the layer with exactly two same-side edges, including the counts for adjacent versus disjoint edges. Nevertheless, every pair separated at **both** \(q=3\) and \(q=243\) modulo \(998244353\).

Exact integer coloring counts show how early equality failed. Measured from the first weight occupied by either tree, the first unequal coefficient occurred at offsets \(0,1,2,3,4\) for respectively \(263,115,35,5,2\) pairs.

**Rebuildable near miss:** Use these zero-indexed seed parent arrays, joining each vertex \(i>0\) to its listed parent:
- A: `0,0,0,0,1,1,2,2,3,4,6,7,9,9,10,12`
- B: `0,0,0,0,1,2,2,3,4,4,5,5,6,8,10,13`

Identify each seed vertex with vertex `1` of a fresh fork with edges `01,02,03,34`. The resulting 80-vertex trees agree on the two-edge layer. Their first occupied weight is 39, and their stable coefficients agree through weight 42. At weight 43 the exact counts are **2,252,200 for A and 2,252,216 for B**. Since \(\prod_{j=1}^{80}(1-q^j)\) has constant term 1, this first difference of \(-16\) is also the first difference of their integer numerators.
