REPORT:

**Every nine-point \(D\subseteq\mathbb Z/25\) has unrestricted optimum exactly 512.** This covers all 2,042,975 labelled sets, or 4,113 affine classes, without imposing symmetry on the family. For \(B=(\mathbb Z/25)\setminus D\), the maximum density is therefore \(512/2^{25}=2^{-16}=2^{-|B|}\). There is no counterexample in this parameter range; the general conjecture is not settled by this test.

For a hole \(X\), let \(W(X)=\{t:X\subseteq D+t\}\). Two holes are compatible exactly when their witness masks meet. Given a minimum-size witness mask \(P\) in the family, the **anchor pool** counts all distinct holes \(Y\) with \(W(Y)\cap P\ne\varnothing\) and \(|W(Y)|\ge |P|\). A one-witness anchor confines the family to one 512-hole block. For a two-witness anchor with blocks \(A,A'\), put \(C=A\cap A'\). Match each \(A\)-exclusive hole \(U\cup V\), where \(U\subseteq C\) and \(\varnothing\ne V\subseteq A\setminus C\), to \((C\setminus U)\cup f(V)\) using a bijection \(f:A\setminus C\to A'\setminus C\). Their union contains the anchor but fits neither block, so at most one per pair is allowed. This again bounds the family by 512.

For the 3,548 classes with maximum nonzero overlap at most five, a down-closed family without a two-point hole has at most 26 holes. Otherwise its minimum witness count \(m\) is at most five. For \(m=3,4,5\), the overlap bound \(\lfloor46m+224m/(m-1)\rfloor\) gives respectively **474, 482, 510**: each anchor block has 46 holes of size at most two, and each larger eligible hole uses at least \(m-1\) of its at most 224 large-hole overlap incidences.

For the remaining classes, exact enumeration of all \(25\cdot512\) block subholes per representative gave:

| Maximum nonzero overlap | Affine classes | Largest anchor pool for \(m\ge3\) | Classes needing a clique bound |
|---:|---:|---:|---:|
| 6 | 523 | 294 | 0 |
| 7 | 40 | 368 | 0 |
| 8 | 2 | 524 | 1 |

**The 524-hole pools give a nonprincipal tie, not a win.** Write \(L=\{0,5,10,15,20\}\), \(R=L+1\), and \(D=L\cup(R\setminus\{21\})\). The only oversized anchor masks, up to translation, were \(\{0,5,10\}\) and \(\{0,5,15\}\). Both pools contain the same 512-hole family: arbitrary subsets of \(L\) together with at most two points of \(R\). Its ten maximal holes are \(L\cup T\) for \(T\in\binom R2\); all 55 pairwise unions, including diagonals, were verified to fit a translate of \(D\).

Each pool has exactly 12 additional holes \(X\subseteq R\): nine triples and three quadruples. Match each to the distinct family member \(\{0\}\cup(R\setminus X)\). Their union is \(\{0\}\cup R\), which fits no translate of \(D\). These 12 disjoint conflicts certify the exact upper bound **\(524-12=512\)** for both pools. For every other \(D\), the principal family of all subholes of \(D\) also attains 512.
