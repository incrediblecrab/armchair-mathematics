REPORT:

**The hypothesis is ruled out for all 70 choices and arbitrary deletions.** Every nice partition of a rank-four subarrangement of these \(E_8\) restrictions is an inductive factorization. Hence some base satisfies **both** Jambu–Paris conclusions. This does not settle the question for arbitrary real arrangements.

The decisive computation searched for a nice partition with **no safe element**: every selected form had to lie on a line containing two selected forms from the same other block. Deletions were unrestricted. All singleton choices were excluded in each of the six hosts, using only verified flat-preserving permutations to transfer exclusions. The rank-three search also returned UNSAT in all 2,721 contraction–singleton cases across the 171 one-element host contractions.

This exhausts the recursion, not just the first deletion. By Proposition 2.4, a safe element gives nice deletion and restriction partitions. The restriction is a subarrangement of the corresponding host contraction. If a deletion drops to rank three, it too embeds in a host contraction: quotient by a host form outside its span. Ranks at most two are inductively factored directly. Induction therefore applies to **each original nice partition**.

As a separate check, I projected the exact host chamber signs for one nice example per host and tested every base. The last column counts bases satisfying both conclusions.

| Simple roots killed | Conjugate choices | Host forms | Example block sizes | Four-wall bases / all bases | Both |
|---|---:|---:|---|---:|---:|
| 0,1,2,3 | 6 | 25 | 1,7,5,5 | 512 / 576 | 48 |
| 0,1,2,4 | 28 | 32 | 1,5,5,7 | 512 / 576 | 48 |
| 0,1,3,4 | 20 | 28 | 1,7,5,6 | 592 / 672 | 32 |
| 0,1,4,6 | 7 | 32 | 1,5,4,6 | 360 / 420 | 32 |
| 0,2,4,5 | 8 | 30 | 1,7,5,9 | 864 / 960 | 288 |
| 1,2,3,4 | 1 | 24 | 1,5,3,7 | 384 / 384 | 384 |

The diagram edges are \(02,13,23,34,45,56,67\). In all six examples, every base matching the full separation histogram also passed the join test. Four walls alone were far from sufficient: in the 19-form example, only 32 of 592 four-wall bases matched.
