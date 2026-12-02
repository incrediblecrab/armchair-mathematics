REPORT:
No counterexample was found. Even with an independent odd slope in every fiber, the exact maximum was \(5N/8\) in every completed search.

| \(q\) | Orders \(N=qM\) | Exact maximum sizes, respectively |
|---|---|---|
| 8 | 64, 128, 256, 512, 1024 | 40, 80, 160, 320, 640 |
| 16 | 64, 128, 256 | 40, 80, 160 |

The matching construction is \(A=\{x:x\bmod 8\in\{1,3,4,5,7\}\}\), using only full or empty windows. The base set contains **zero cubes among its \(5^3=125\) ordered generator triples**, including repetitions. Any cube in the pullback would project to one in the base set.

Through \(N=256\), the independent-slope SAT search ruled out size \(5N/8+1\) for both \(q\)'s. This also excludes larger windows unions: shortening a window one point at a time preserves cube-freeness.

For \(q=8\) at \(N=512,1024\), exhaustive enumeration ruled out a necessary pair of sets in \(\mathbb Z_{N/4}\): the scaled multiples-of-four part \(E\) and a densest odd coset modulo four, \(C\). The repeated-generator cubes force \(|E|>N/8\) in any counterexample, and the bound at the preceding order forces \(|C|>5N/32\). After trimming to those thresholds plus one, respectively, **no compatible pair remained**: every cube-free \(E\) and candidate \(C\) had \(x,y,x+y\in E\) with a translate of \(\{0,x,y,x+y\}\) in \(C\), giving a cube in the original group.

Changing relative slopes gave no gain at the completed orders. The larger tests (\(q=8,N=2048\) and \(q=16,N=512,1024\)) timed out. The evidence disfavors this window construction as a route to a counterexample; it does not settle the unrestricted conjecture.
