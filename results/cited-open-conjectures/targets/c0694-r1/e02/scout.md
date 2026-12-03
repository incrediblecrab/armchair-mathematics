**I do not have a counterexample.** The classical character formulas settle the proposed degree-64 test: **every integer kernel vector passes**. At degree 16, there is an obstruction to imposing the proposed image symmetry on the Hamming-code cosets themselves. It does not rule out a less symmetric tiling.

**1. Degree 64: one character row suffices.** Use the Murnaghan–Nakayama rule and Littlewood’s core–quotient character formula with \(\lambda=(8^8)\). This partition has content sum zero. It is self-conjugate, so its character vanishes on every odd class.

Write \(D_p=(p^{\lfloor64/p\rfloor},1^{64\bmod p})\), omitting zero multiplicities. Among the specified test classes, the even ones are precisely
\[
(k^{64/k})\quad(k=2,4,8,16,32),\qquad
(k^{63/k},1)\quad(k=3,7,9,21,63),
\qquad (31^2,1^2),\quad B=(4,2^{29},1^2).
\]
The useful extra cancellation is **\(\chi^\lambda(B)=0\)**. Removing the two fixed points first leaves \((8^7,6)\) or its transpose. Each is obtained from the square by removing a rim domino, so its 2-quotient consists of \((4^4)\) and \((4,4,4,3)\): one of the square’s two quotient components has lost its corner. Both components are self-conjugate. Littlewood’s formula therefore evaluates the remaining character, up to sign, as an induced character at \((2,1^{29})\). That induced character is unchanged by tensoring with sign, hence is zero on this transposition.

Here is the arithmetic certificate; the minima range only over the proposed test classes.

| \(p\) | \(v_p(\lvert D_p\rvert\chi^\lambda(D_p))\) | Minimum \(v_p(\lvert D\rvert)\), all \(D\ne D_p\) | Minimum \(v_p(\lvert D\rvert)\), even \(D\notin\{D_p,B\}\) |
|---|---:|---:|---:|
| 2 | 7 | 5 | 16 |
| 3 | 2 | 2 | 14 |
| 7 | 1 | 1 | 6 |

The class-size columns follow from \(\lvert D\rvert=64!/\prod_i i^{m_i}m_i!\). For the character column, \(\lvert D_p\rvert\) is a \(p\)-unit. The square has respectively \(32,21,9\) hooks divisible by \(p\), leaving cores of size \(0,1,1\). With \(a=\lfloor64/p\rfloor\), the absolute character value is \(a!/\prod_{p\mid h}(h/p)\), over hooks of the square.

Now let \(u\) be any integer kernel vector. In the square’s row equation, the odd classes and \(B\) disappear. Comparing the first and last valuation columns forces \(2^9\mid u_{D_2}\), \(3^{12}\mid u_{D_3}\), and \(7^5\mid u_{D_7}\). The middle column then gives
\[
2016=2^5\,3^2\,7\ \mid\ \sum_D u_D\lvert D\rvert .
\]
Thus **the whole specified family of signed class sums is inconclusive**, not just the individual classes. No kernel-basis enumeration is needed.

**2. Degree 16: distinguish symmetry of matchings from symmetry of phases.** The classical code here is \(RM(1,3)\), the extended binary Hamming code. Suppose the active matchings are \(AGL(4,2)\)-invariant and satisfy the switch equations. In coordinates \((z,b)\in\mathbb F_2^3\times\mathbb F_2\), the translation matching
\[
M=\bigl\{\{(z,0),(z,1)\}:z\in\mathbb F_2^3\bigr\}
\]
must be active. Its stabilizer is transitive on all 56 switch neighbors: affine maps on \(z\) are transitive on pairs of edges, and a shear \((z,b)\mapsto(z,b+\ell(z))\) interchanges the two switches when \(\ell\) differs on the chosen edges. If \(M\) were inactive, it would therefore have zero or 56 active neighbors, not four.

There is an explicit obstruction at this forced matching. Order its edges by \(z=\pi(i)\), where \(\pi\) swaps \(000\) and \(100\) and fixes the other six indices. The image shear \(b\mapsto b+z_1\) preserves this ordering but adds the orientation word \(i\mapsto(\pi(i))_1\). That word is **not** in \(RM(1,3)\): it differs from \(i\mapsto i_1\) in exactly two positions, whereas a nonzero affine word has weight four or eight. The shear thus moves *every* coset of the prescribed code to a different coset. A phase search requiring one coset per ordering cannot impose this image stabilizer. Using image symmetry only for the active-matching equations remains valid.

**3. Degree 16 local seeds: use Kramer–Mesner orbit incidence.** The classical Kramer–Mesner method applies with cyclically ordered objects rather than subsets; incidence means deleting a point from a cycle. An exact check on the matrix is that every target 4-cycle has **32** candidate extensions: its support spans an affine hyperplane of eight points, and each of the eight outside points has four insertion gaps. Every candidate 5-cycle covers **five** rows. These counts also hold for the orbit matrix with multiplicities because both actions are free. Orbit columns with an internal distance conflict must be discarded, and conflicting column pairs cannot both be selected.

I know no pre-existing phase table or full center set from this construction. Even an exact 18-orbit local cover would certify only the local seed, not a tiling of \(S_{16}\).
