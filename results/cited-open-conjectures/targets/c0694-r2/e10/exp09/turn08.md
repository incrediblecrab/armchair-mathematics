REPORT:

**No counterexample. Every \(n=36\) table in the proposed \(\mathrm{AGL}(1,7)\times C_{15}\) construction fails**, regardless of the bijection from states to marker slots. The obstruction is an exact histogram constraint on the \(C_5\) quotient. It does not settle the unrestricted tiling conjecture.

**What a tiling would force.** Let \(F\) count even centers satisfying \(q\) specified label-position assignments. Write \(F_{ij}\) for the count after exchanging two assigned positions and \(F_{-i}\) for the count after dropping assignment \(i\). Counting transposition products covering the odd permutations with those assignments gives
\[
\left(\binom{36-q}{2}-q\right)F+\sum_{i<j}F_{ij}
=\frac{(36-q)!}{2}-\sum_iF_{-i}.
\]
The diagonal dominance margin is \(630-36q>0\) through \(q=17\). Thus induction from \(F=34!\) at \(q=0\) gives the unique counts \(F=(36-q)!/1260\). Fixing \(k\le15\) ordinary label-position assignments and summing over the two marker orders therefore forces **each state** to occur \((34-k)!/630\) times on that ordinary-word fiber. In particular, its five quotient counts must be equal.

**Why every table violates this constraint.** Write \(c_i(d)\) for the \(C_{15}\) coordinate of \(A_i(d)\), reduced modulo 5. Pin labels \(1,\ldots,4\) at the ends, with \(K\in\{0,\ldots,4\}\) of them after the core \(5,\ldots,34\), and pin \(34\) last in the core. The remaining core ranks \(j=1,\ldots,29\) have independent inversion digits \(d=0,\ldots,j-1\); their quotient charges are \(c_{j+4}(K+d)\).

For each such window, form two five-bin histograms: one counting digits by charge, the other summing \(d\) by charge. Call a window bad if both are flat. Only \(j=5,10,15,20,25\) can have flat counts, and \(j=5\) cannot be bad: one digit per bin gives five distinct digit sums. For each other rank, **at most one shift is bad**. Indeed, two bad shifts separated by \(\delta\le4\) would remove and add strips with identical charge counts. Some charge is absent from both strips, leaving its absolute digit-index sum unchanged. But flatness of both histograms requires that sum to increase by \(\delta j/5>0\).

Thus four ranks can forbid at most four of the five shifts. Choose a remaining \(K\), and weight by \(d\) at precisely those ranks whose count histogram is flat. The weighted character sum at a primitive fifth root is **nonzero**: it factors over the independent digits, and each selected histogram is nonflat. Yet each weight \(d\) is a sum of indicators that a particular smaller core label lies to its right. Expanding the product and fixing the positions of those compared labels expresses the weighted sum as a sum over fibers with at most \(4+1+2\cdot5=15\) ordinary pins. Every such fiber must have character sum **zero** by the forced histogram. This contradiction excludes the family.

**Concrete checks.** All 128 initial tables passed the 562-state identity-neighborhood test and failed at \((2\,3)\). All 16 tables constructed to pass the six \(S_3\) neighborhoods failed at \((3\,4)\). A separate identity-perfect lift had eight-pin \(C_5\) counts differing from \(26!/5\) by exactly \((5210,8430,0,-8430,-5210)\). It also failed uniqueness directly: its even centers \(e=(35,3,1,36,2,4,\ldots)\) and \(f=(35,1,4,36,2,3,\ldots)\), in one-line notation with common suffix \(5,\ldots,34\), satisfy \((2\,3)e=(3\,6)f\) under the paper’s multiplication convention.
