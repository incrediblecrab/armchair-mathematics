REPORT:

Every \(B\subseteq\mathbb Z/39\) with \(H>2/3\) admitted a binary basis certificate. **No counterexample exists at \(n=39\): the exact maximum is \(2^{39-|B|}\) for every \(B\), without any symmetry assumption on the family.** This supports the conjecture but does not settle it for arbitrary \(n\).

Of 293,817,838 affine/complement classes, 293,788,159 had \(H\le 2/3\) and are covered by the signature bound. Counting distinct translates, the remaining 29,679 classes split as follows: 1 periodic, 27,088 first found by a close unit shift, 2,073 by a close gcd-3 shift, and 517 by \(d(13)\le3\). Exhaustive enumeration found no seven-point set with the exceptional distance profile. The largest group had smaller-side size seven: 16,659 classes.

Order-3 and order-13 labels certified 15 and 1,618 classes, respectively. Unrestricted greedy labels certified 27,932 more. The last 114 all had smaller-side size 16–19; changing individual columns to repair deficient ranks certified every one. Exact binary elimination checked **1,157,481 translate ranks and 1,157,481 complementary ranks**.

One reproducible repair certificate is \(B=\{0,3,\ldots,36\}\cup\{1,2,4\}\), with \(|B|=16\) and \(H=7183/4096\). Its binary columns, encoded as integers in residue order \(0,\ldots,38\), are:

```text
3257 51585 53463 18052 5173 44319 60618 5911 57700 45264 17339 60675 43907
35128 34837 47605 45375 6375 55145 36958 47333 42898 57240 60728 50176 18497
39356 57327 27403 55973 41211 54969 35652 37236 6829 31468 61345 58690 32580
```

Every translate has rank 16. Thus every nonzero row-space word is nonzero somewhere on **each** translate. Two distinct incidence vectors in the same row-space coset therefore cannot both contain a common translate. A valid family takes at most one vector per coset, giving \(2^{23}=8{,}388{,}608\) members, attained by all supersets of \(B\).
