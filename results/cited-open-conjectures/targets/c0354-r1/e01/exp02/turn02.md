REPORT:

**No counterexample.** In all 22 crossing configurations, the largest retained family had exactly the size \(P\) of the starting Katona product. The maximum gain was zero.

| \((n,p,q)\) | Optimal block sizes \((|X|,n-|X|)\) | Exact retained maximum \(P\) | Min-cut at the largest crossing \((5,5)\) |
|---|---:|---:|---:|
| \((36,3,5)\) | \((13,23)\) | 4,041,620,800 | 2,936,302,740 |
| \((44,4,8)\) | \((14,30)\) | 373,821,224,146 | 288,929,839,086 |

For each row, the computation tested all 11 ordered pairs \((b,c)=(|X\setminus X'|,|X'\setminus X|)\) with \(1\le b,c\le5\) and \(c-b\in\{-2,0,2\}\). In every case, the verified integer flow and cut both equaled \(W\), the entire weight exclusive to the second product. The union had size \(P+W\), but gaining any collection of new profiles required discarding at least as much weight.

This also rules out gaining by taking **parts of profiles** in these same unions. For each conflicting profile pair, permutations within the four cells act transitively on each profile, so every set on a given side has the same number of conflicting partners on the other. Distributing the profile-edge flow equally over those actual conflicts gives total flow \(W\) with load at most one per set. At least \(W\) sets must therefore be discarded to meet every conflict. The crossing-splice hypothesis is ruled out for the tested pairs; the general conjecture remains undecided by this computation.
