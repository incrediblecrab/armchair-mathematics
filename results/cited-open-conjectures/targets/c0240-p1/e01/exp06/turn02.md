REPORT:
**No counterexample.** For all seven tested values of \(h\), the unrestricted maximum is exactly \(2^{3h+3}\), attained only by taking all supersets of a fixed translate of \(B\). Since \(|G|=9h\) and \(|B|=6h-3\), the maximum density is exactly \(2^{-|B|}\).

| \(h\) | Hole classes | Upper bound without a common translate of \(B\) | Exact maximum |
|---:|---:|---:|---:|
| 2 | 439 | 322 | 512 |
| 4 | 1,723 | 12,686 | 32,768 |
| 5 | 2,824 | 99,030 | 262,144 |
| 7 | 6,214 | 6,293,852 | 16,777,216 |
| 8 | 8,611 | 50,336,106 | 134,217,728 |
| 10 | 15,079 | 3,221,241,788 | 8,589,934,592 |
| 11 | 19,258 | 25,769,835,648 | 68,719,476,736 |

The upper bounds use the paper’s pairwise condition directly. Two hole sets \(G\setminus S_1,G\setminus S_2\) are compatible exactly when some translate of \(D\) contains both. I grouped holes by the set of translates containing them and computed each class weight by the stated intersection-closure recurrence. A class supported on just one translate forces every compatible hole into that translate, giving the canonical bound. Otherwise, fix the earliest translation orbit represented in a clique and translate one selected class to its representative. Its weight plus the weights of **all** compatible classes in the same or later orbits bounds the clique, even before checking compatibility among those other classes. The largest such sum is the third column; every entry is strictly below the canonical size.

Together with the supplied \(h\ge13\) bound and the known \(|B|=3\) case at \(h=1\), this rules out the crossed-coset family for every \(h\) coprime to \(9\), exactly when \(G\) is cyclic. It does not settle the conjecture for arbitrary \(B\).
