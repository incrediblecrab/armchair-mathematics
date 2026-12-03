REPORT:

**No counterexample on the 72-shape grid.** All **3,810 nonconstant monomial coefficients** were strictly positive, and every constant term was zero. This rules out a witness in any degree on the specified grid, not just a negative linear term. It supports the conjecture but does not prove it for other shapes.

For each \(B\), the smallest linear coefficient occurred at \(\lambda=(2B,B,B-2)\), \(\mu=(B-3)\):

| \(B\) | Minimum \([t]P(t)\) |
|---:|---:|
| 10 | \(10015169/34251317100\) |
| 16 | \(375808152509/5592025305844560\) |
| 24 | \(26066431678980431/1352535006958936032960\) |
| 32 | \(990058259100555546997085/123749361921496638930234087456\) |

Lengthening the first row from \(B+2\) to \(2B\) decreased the linear coefficient in **all 36** matched comparisons. The closest case was \((64,32,30)/(29)\), with \(P(0),P(1),P(2),P(3)=0,1,18702,65229801\).

For each shape, I summed the prescribed determinant over the entry at \((2,2)\) and took forward differences \(c_k=\Delta^kP(0)\). Independently, I counted strict \(k\)-step chains from \(\mu\) to \(\lambda\) by coordinatewise prefix sums on padded strict partitions. The two counts agreed for every \(k\) on every shape. Expanding \(P(t)=\sum_k c_k\binom tk\) in exact integer arithmetic after scaling by \(|\lambda/\mu|!\) gave the signs above.
