REPORT:
**The three-hole dyadic shell family is ruled out for every \(k\ge 10\).** Every hole pattern, including ones with different holes on opposite rays, has an odd plane direction with normal \((a,b,0)\). This supports a positive answer to Question 1.1 but does not settle it.

Project onto the \(xy\)-plane. The origin survives, and each of the eight signed planar rays retains at least \(k-3\) exponents: an exponent disappears only if all three rays above it delete it. At \(k=10\), even allowing these eight hole sets to vary independently, the exact projection-parity constraints for 204 secant normals and one generic normal were **UNSAT**.

An independent enumeration gives a smaller certificate. Group the four planar lines into two orthogonal pairs: the coordinate axes and the diagonals. On each line, call an exponent *asymmetric* if exactly one sign retains it. Since the origin survives, an even generic projection count requires an odd total number of asymmetric exponents, counted across lines. Thus one orthogonal pair has an odd-asymmetry line and an even-asymmetry line.

For that pair, test normals whose two dot products with its radial generators have ratio \(\pm 2^{s}\), in both orders, for \(s\ge2\). Only the selected lines can collide: the other two dot products have distinct odd parts \(2^s-1\) and \(2^s+1\), both greater than one. At \(k=10\), there were **227,431,360** ordered pairs of signed retention patterns of the required parities. Imposing even collision counts for \(s=2,3,\ldots,9\) left successively
\[
15{,}668{,}976,\quad 1{,}225{,}124,\quad 105{,}800,\quad 11{,}584,\quad
1{,}504,\quad 276,\quad 100,\quad \mathbf{0}.
\]
Thus one generic normal and 64 explicit ratio normals suffice at \(k=10\); no enumeration of the remaining spatial directions is needed.

**Why increasing \(k\) cannot help.** Let \(D,E\) be the odd and even asymmetry sets of the selected lines. XORing the collision parities for the two signs gives \(|(D+s)\cap E|\) even for every \(|s|\ge2\). If \(E\ne\varnothing\), the extreme differences in \(E-D\) each occur exactly once, so both lie in \([-1,1]\). Hence \(D=\{t\}\) and \(E=\{b,c\}\subseteq\{t-1,t,t+1\}\). If \(E=\varnothing\), the same extreme-difference argument applies to \(D\) and the second line’s common retention set, forcing that set to have at most three exponents, not \(k-3\ge7\).

Let \(F\) be the fuller sign on the first line. It misses at most two exponents, since the other sign retains \(F\setminus\{t\}\). Outside \(\{t-1,t,t+1\}\), the signed collision equations force both second-line retention indicators to equal
\[
g(n)=1_F(t+b-n)\mathbin{\mathrm{XOR}}1_F(t+c-n).
\]
Inside those three positions the signs differ at \(b,c\), so one sign differs from \(g\) in at most two positions overall. Fold \(g\) modulo \(k\) by XOR: it is the difference of two reflected translates of \(F\), each missing at most two residues, so its support has size at most four. The chosen sign therefore retains at most **six** exponents. Every sign must retain at least **seven**. This contradiction excludes the entire proposed fallback.
