REPORT:

**The two-shared-gateway hypothesis is ruled out for its full parameter range.** For core orders \(k,h\) with \(h\in\{k,k+1\}\), all positive twin multiplicities, all attachment sets meeting both cores, and either gateway cut, the exact computation certified
\[
2m-\lambda_1^2-(\lambda_2+1)^2\ \ge\ \frac{21}{64}.
\]
Thus the paper’s \(\lambda_1R\ge m\) gives
\[
R-(\lambda_2+1)\ \ge\
\frac{(\lambda_1-\lambda_2-1)^2+21/64}{2\lambda_1}>0.
\]
There is no counterexample in this family; the general conjecture remains open.

**Exact certificate.** Removing the \(p_1+p_2-2\) gateway twin-contrast modes of \(A+I\) removes only eigenvalues equal to \(1\). The two leading eigenvalues \(y=\lambda_1+1\) and \(x=\lambda_2+1\) remain, since the two cores already give \(x\ge k\ge1\) by interlacing. If \(E\) is the sum of squares of the remaining eigenvalues after these top two, the trace identity gives
\[
2m-\lambda_1^2-x^2=E+2y-(k+h+3).
\]
One-type Schur complements bounded positive and negative contributions to \(E\); compression onto the two core means and one gateway mean also lower-bounded \(y\). These bounds require neither a particular overlap nor a particular gateway cut.

For \(k<8\), every attachment count was checked. For \(k\ge8\), counts on a core of order \(n\) were covered by \(\{1\},[2,n/2],[n/2,n-1],\{n\}\). The Schur tests attain their minima at rectangle corners: below the core orders they are concave in each count, and above both orders they are increasing. After clearing denominators, the corner inequalities were certified on the entire integer ray by nonnegative forward differences through degree three. Affine dependence on multiplicity covered every \(p_i\ge2\) by checking the value at \(2\) and the slope. The smallest certified margins, in units of \(1/64\), were \(25\) for \(k<8\), \(21\) for \(h=k\ge8\), and \(53\) for \(h=k+1,\ k\ge8\).

The gap can nevertheless tend to zero. Take two \(K_k\)’s, \(k\ge3\), and two nonadjacent singleton gateways. Partition each core into sets of sizes \(k-1\) and \(1\); let one gateway see the large set on the left and the singleton on the right, and the other see the complementary sets. The graph is \(k\)-regular, so \(R=k+1\), and the exact quotient gives
\[
R-(\lambda_2+1)=\frac{8}{k+3+\sqrt{(k+3)^2-16}}\sim\frac4k.
\]
This is an explicit near-equality family, not a violation.
