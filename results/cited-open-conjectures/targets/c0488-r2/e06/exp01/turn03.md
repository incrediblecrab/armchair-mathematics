REPORT:

**No counterexample in the specified family.** Of 39,152 jets tested, 324 met the cubic-rank target. Every one forces the same twisted cubic into the base of its entire cubic kernel. Thus no passing jet admits a regular \((2,3,3,3)\) triple on \(Q\).

| Length \(L\) | Field | Distinct jets | Rank target | Passing | Passing with \(H_Y(1)=5\) |
|---:|---|---:|---:|---:|---:|
| 14 | \(\mathbb F_3\) | 3,299 | \(\le12\) | 25 | 10 |
| 14 | \(\mathbb F_5\) | 12,509 | \(\le12\) | 81 | 36 |
| 16 | \(\mathbb F_3\) | 4,835 | \(\le13\) | 49 | 32 |
| 16 | \(\mathbb F_5\) | 18,509 | \(\le13\) | 169 | 120 |

**Exact obstruction.** Set \(k=12\) for \(L=14\) and \(k=13\) for \(L=16\). The passing jets are precisely those with \(u=t^2+\delta_u,\ v=t^3+\delta_v\), where each correction is zero or a single term of exponent at least \(k\). Indeed, modulo \(t^k\) these jets agree with \(C(t)=[1:t:t^2:t^3:0]\). The 35 cubic monomials on \(C\) span \(1,t,\ldots,t^9\), so lifting from \(t^k\) to \(t^L\) gives rank at most \(10+L-k\), exactly the target. There are \([1+(L-k)(p-1)]^2\) such jets, matching the exhaustive modular rank count in every row.

For any kernel cubic \(F\), the polynomial \(F(C(t))\) is therefore divisible by \(t^k\) but has degree at most nine. It vanishes identically. Since \(C\subset Q\), every proposed triple has a positive-dimensional intersection before linkage. The conjectured bounds \(H'_7(3,4)=39\) and \(H'_8(3,4)=37\) survive this test; the computation does not rule out jets outside the enumerated family.
