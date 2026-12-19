REPORT:
Neither coset action is a counterexample. In both cases, the long-cycle test alone certifies that **more than half** of \(A_n\) consists of derangements, exceeding \(89/325\).

| Coset action | Certified cycle lengths \(k\) | Exact proportion of \(A_n\) containing one |
|---|---|---:|
| \(A_{31}/\mathrm{GL}_5(2)\) | \(16\le k\le29\), except \(21\) | \(1387684969477/2329089562800\) |
| \(A_{63}/\mathrm{GL}_6(2)\) | Every \(32\le k\le61\) | \(12757396882712863514861641/19068820711335843024376800\) |

Take \(H=\mathrm{GL}_d(2)\) acting on the \(n=2^d-1\) nonzero binary vectors. I computed its element orders by enumerating monic binary polynomials \(f\) of degrees \(1\) through \(d\) with constant term \(1\), taking the multiplicative order of \(x\bmod f\). This is exhaustive by the minimal polynomial, and each order is realized by a companion matrix padded with an identity block. No listed \(k\) divides any resulting order. Hence a permutation containing such a cycle cannot be conjugate into \(H\) and fixes no coset.

The proportions are exact for the counted subsets: since \(k>n/2\), the cycle is unique and the events for distinct lengths are disjoint. Since \(n-k\ge2\), exactly half the permutations of the remaining letters give even parity. Thus each length contributes \(1/k\) in \(A_n\). The sums are **lower bounds on the full derangement proportions**: they rule out both candidates without deciding Question 2.24 in general.
