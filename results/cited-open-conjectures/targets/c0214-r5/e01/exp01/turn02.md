REPORT:

No counterexample exists in the specified family. For all \(\binom{28}{4}=20{,}475\) outer shapes and both deletions, the constant coefficient was zero and **every nonconstant coefficient was strictly positive**. This rules out the hypothesis in the tested range and supports, but does not prove, the general conjecture.

| Deleted shape \(\mu\) | Positive coefficients | Linear coefficient at seed \((24,15,7,2)\) | Smallest linear coefficient in the search |
|---|---:|---:|---:|
| \((1)\) | 1,167,075 | \(298990223/11564786703600\) | \(2825870911573/231438827660940900\) |
| \((2)\) | 1,146,600 | \(105525959/4081689424800\) | \(55966028785301/4583617757577658800\) |

For both deletions, the linear coefficient attained its minimum at \((28,27,26,25)\) and its maximum at \((4,3,2,1)\). Even the minima were positive by exact rational arithmetic.

The computation counted straight fillings \(F_\lambda(t)\) as \(t\)-step weak chains of strict diagrams from \(\varnothing\) to \(\lambda\), ordered by diagram containment. Subtracting \(F_\lambda(t-1)\) retains exactly the fillings whose minimum cell is zero; removing that cell gives the first skew count. The next cell is again the unique minimum, so a second backward difference gives the second skew count. For each deletion of \(r\) cells, exact interpolation at \(t=2,\ldots,|\lambda|-r+2\) determined all coefficients, not just the linear term.
