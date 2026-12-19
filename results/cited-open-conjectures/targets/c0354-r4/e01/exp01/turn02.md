REPORT:

No hybrid beats the product benchmark in any of the three unions. The exact gain is **zero** at \(n=27,31,35\), even when a hybrid can retain individual sets rather than whole types.

| \(n\) | Products | Union size | Max flow = min cover | Retained weight = \(M\) | Retained types | \((\min I,\min O)\) |
|---:|---|---:|---:|---:|---:|:---:|
| 27 | \(P_{12},P_{14}\) | 25,985,024 | 5,443,152 | 20,541,872 | 288 | \((2,2)\) |
| 31 | \(P_{14},P_{16}\) | 424,411,136 | 83,346,120 | 341,065,016 | 392 | \((2,2)\) |
| 35 | \(P_{16},P_{18}\) | 6,903,037,952 | 1,280,310,460 | 5,622,727,492 | 512 | \((2,2)\) |

**Exact retained type list, in range notation:** Set \(a=(n-3)/2\) and \(h=a/2\). On consecutive blocks of sizes \((a,1,1,1,a)\), the cut retained precisely
\[
\bigl\{(i,x,y,z,j):\ h+1\le i\le a,\quad x,y,z\in\{0,1\},\quad 0\le j\le h-y-z\bigr\}.
\]
This is \(P_a\). The minima were checked over all retained type pairs, including equal types. In every row, \(I=2\) is attained by pairing type \((h+1,0,0,0,0)\) with itself; \(O=2\) is attained by pairing \((h+1,0,0,0,h)\) with \((h+1,1,0,0,h)\).

**Why the cut rules out every hybrid:** The verified integer flow saturates the full weight of both exclusive sides. Distribute each type-to-type flow uniformly over the actual conflicting set pairs between those types. Within-block permutations act transitively on each type, so each individual set receives total matching weight one. Thus any collection of new sets conflicts with at least as many old sets as it adds.

The tied-product mixing hypothesis is ruled out for these three unions. This is consistent with the conjecture but does not settle it outside them.
