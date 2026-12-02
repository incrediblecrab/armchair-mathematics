REPORT:

Both union-bucket inequalities fail, but **Conjecture 7.3 is not refuted**. An eight-atom binary matroid has a six-atom bucket with \((b_1b_3)_U=6<10=(AC)_U\) and \((B^2)_U=36<40=4(AC)_U\).

Take the columns of \(\mathbb F_2^5\) in atom order \(1,2,4,7,3,27,8,16\), where bit \(j\) is the coordinate of \(e_{j+1}\), starting at bit zero. Set \(U=\{1,2,3,4,8,16\}\). Labeling covers in the **full eight-atom lattice** by their minimum new atom gives exactly two chain-label bases contained in \(U\):

| Label basis | \(A\) | \(b_1\) | \(b_2\) | \(b_3\) | \(C\) |
|---|---:|---:|---:|---:|---:|
| \(U\setminus\{3\}\) | 1 | 4 | 8 | 6 | 10 |
| \(U\setminus\{2\}\) | 1 | 1 | 0 | 0 | 0 |

An ordered pair has union exactly \(U\) iff it uses different rows. Thus \((b_1b_3)_U=4\cdot0+1\cdot6=6\), \((AC)_U=1\cdot0+1\cdot10=10\), and \((B^2)_U=2\cdot18\cdot1=36\). Of all \(40{,}320\) atom orders on this matroid, 720 had a strong failure and 144 had a weak failure. Weak failures also occurred in 2,915 of 8,800 sampled positive-\(AC\) buckets for the ternary quadratic zero/square restriction; that sample was targeted, not uniform.

For the whole eight-atom matroid, the lattice has rank sizes \((1,8,24,32,17,1)\) and 606 maximal chains. Direct incidence-algebra inversion of the reduced sign-twisted reverse characteristic kernel gave
\[
H^*(x)=12+216x+499x^2+216x^3+12x^4.
\]
Its gamma polynomial is \(12+168y+91y^2\), with discriminant \(23{,}856\). The squarefree degree of \(H^*\) is four, and its exact Sturm count on \((-\infty,0)\) is four. The obstruction is therefore to proving the discriminant bound **separately for every union in an arbitrary atom order**, not to the global bound.
