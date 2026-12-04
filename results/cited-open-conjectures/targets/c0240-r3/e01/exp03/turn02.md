REPORT:

The two-fibre count hypothesis is ruled out. For all 126 nonempty proper \(C\subset\mathbb Z_7\), none of the 12,870 upward-closed profile regions even attained the conjectured size \(2^{14-|B|}\). The closest attained exactly half.

| \(\lvert C\rvert\) | Conjectured size | Exact maximum within the search (number of choices of \(C\)) |
|---:|---:|---|
| 1 | 512 | 64 (7) |
| 2 | 256 | 15 (21) |
| 3 | 128 | 8 (1), 15 (34) |
| 4 | 64 | 8 (4), 15 (31) |
| 5 | 32 | 8 (9), 15 (12) |
| 6 | 16 | 8 (7) |

For each \(C\), the computation checked all \(2^{14}\) intersection masks for a translate using **one common shift** in both fibres, allowing a fibre swap. Each region was then tested on every pair of minimal profiles, including self-pairs. This test is exact: every mask with the coordinatewise minimum intersection counts is realizable, and containing a translate is preserved under taking supersets.

The empty-\(C\) control recovered equality: requiring at least six points in the first fibre gives \(8\cdot128=1024\) members. A closest nonempty example is \(C=\{0,1,2,3,4,5\}\), requiring all seven points in the first fibre and at least six in the second. All 36 unordered member pairs, including self-pairs, passed a direct translate check, but the family has only 8 members against the target of 16. This rules out the proposed construction, not a counterexample among families that depend on which points are present.
