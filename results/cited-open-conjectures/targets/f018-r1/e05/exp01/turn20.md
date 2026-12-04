REPORT:

**No \(A_6\) counterexample was found. The proposed six-factor family is a dead end for counterexamples:** in the ordered seed \((03,36,06,02,35,68)\), every product of nonnegative powers of \((25,58,28,24,57,18)\) is log-concave in all six directions. The Ferrers argument proves this for the three central directions; a separate endpoint-table argument is needed for the three outer directions. This does not settle \(A_6\) for other supports or seeds.

**Exact search beyond the family.** In this seed there are 252 compatible non-initial supports realizing all three turns. I exhausted every positive power vector on every such support at total degrees 9 and 10, in all six directions. The counts include rotations. The test started from supported endpoints two steps apart, so a missing midpoint would have been detected.

| Degree | Monomials | Positive-endpoint triples | Minimum \(M^2/(LR)\) |
|---:|---:|---:|---:|
| 9 | 14,742 | 69,226,581 | \(25/16\) |
| 10 | 25,542 | 216,907,785 | \(3/2\) |

All **286,134,366** inequalities were strict. The degree-10 minimum is attained by \(14^3\,17^3\,18^3\,47\): its \(03\)-row at Laurent center \((-2,-3,-1,-9,-4,-4)\) is \((84,126,126)\). Higher-degree tests were sampled, not exhaustive.

**Central-direction certificate.** Write \(a=(03,36,06)\), \(x=(02,35,68)\), with cyclic indices. Independent Ptolemy calculation gives \(25=G_0/(a_0a_1)\) and \(24=(G_0+a_0a_1)/(a_0a_1x_1)\), and their rotations, with
\[
G_i=a_i+x_{i+1}a_{i+2}+x_ix_{i+1}a_{i+1}.
\]
Thus the proposed walk encoding is exact, including the optional mark only on a length-zero walk. If \(N_i\) copies start at \(i\) and \(h_i\) is the \(x_i\)-load, the unmarked endpoint count is \(E_i=N_i+h_{i-1}-h_{i+1}\). In particular, fixing the three loads fixes the endpoints **before** marks are counted.

Rotate to free \(a_1\). The other two central exponents now fix two mark counts. Choose the marked copies with their binomial multiplicities and delete their forced zero walks, subtracting them from both the start and endpoint counts. Write \(R_i\) for the reduced start counts and \(n_{ij}\) for the remaining endpoint table. The deletions change no load, so
\[
n_{00}+(R_1-n_{12})=R_0+R_1-h_1.
\]
The two terms count successes on the nested endpoint sets \(\{0\}\) in group 0 and \(\{0,1\}\) in group 1; group 2 has no successes. The endpoint counts and this one load determine the other two loads.

Give each labeled copy its own success variable. The assignment enumerator is the Ferrers permanent with columns repeated according to the reduced endpoint counts, divided by the product of their factorials. It is real stable by the monotone-column permanent theorem. **Degree extraction is justified:** homogenize this nonnegative stable polynomial with one additional variable, then extract the complementary power of that variable by differentiation and specialization at zero. The resulting homogeneous component of degree \(R_0+R_1-h_1\) is stable or zero. Set eligible group-0 success variables to \(1+a_1\) and all others to \(1\). This gives the actual row up to a positive scalar and a monomial shift, hence every nonzero row is real-rooted and log-concave. All three rotated constructions matched the **entire** Ptolemy coefficient dictionaries for power vectors \((1,1,1,2,2,2)\), \((2,1,1,3,2,2)\), and \((0,2,1,5,3,2)\).

The argument extends to **597 of the 756** all-turn central support/direction pairs: 342 have a constant number of free mark opportunities at fixed loads, and 255 have only right-hand zero marks to force after constant factors are removed. If a forced deletion overlaps the free eligible set, one must symmetrize the **per-copy** polynomial over the deletion-eligible labels before specializing. This preserves multiaffine stability by diagonalization and polarization; summing already-specialized stable polynomials would not justify the result.

**Outer-direction certificate for the proposed family.** Rotate to free \(q=h_1\). For fixed central numerator exponents \(A\), the number of forced marks in group \(i\) is \(k_i=A_{i+1}-E_{i+1}\). Choose and delete them from the \(m_i\) eligible copies, leaving \(R_i=N_i-k_i\). Then \(R_0\) is constant, \(R_1=C+q\), and \(R_2=F-q\).

Here is the summand that establishes log-concavity without assuming the outer rows are real-rooted. Eliminate the length-two count in group \(i\) by Vandermonde. Put \(l=i+1,\ r=i-1\), let \(u,v\) be the length-two counts in groups \(l,r\), and set
\[
w=h_r-u-v,\qquad D_i=R_r+h_l-h_r.
\]
The row coefficient is the sum over \(u,v\) of
\[
\left(\prod_g {m_g\choose k_g}R_g!\right)
\frac{(w+D_i)!}{w!}\prod_{b\in J}\frac1{b!},
\quad
J=(u,h_l-u,R_i-h_l+u,R_r-h_i+h_l-u,\,
v,R_r-v,R_l-h_r+v,h_i-v).
\]
Infeasible summands are zero. This follows by writing the zero count of group \(g-1\) as \(R_{g-1}-h_g+t_g\), where \(t_g\) is the length-two count, in the three labeled multinomial coefficients.

All three \(D_i\) are independent of \(q\), and their sum is \(\sum_iR_i\), so on a nonempty row one can choose \(D_i\ge0\). For eliminations \(i=0,1,2\), respectively substitute \((u,v)=(s,-t),(-s,t),(s,q-t)\). Every argument in \(J\), and \(w\), is then a constant plus a difference of two of \(0,q,s,t\). Both \(1/b!\) and \((w+D_i)!/w!\) are log-concave on their supports. So is \({m\choose k}(N-k)!\): its consecutive ratio is \((m-k)/((k+1)(N-k))\), decreasing for \(m\le N\).

Consequently the summand satisfies the coordinatewise discrete midpoint inequality in \((q,s,t)\): for each difference argument, the two rounded midpoint values are the two nearest integers to its average. The discrete midpoint Prékopa–Leindler inequality, applied to sum out \(s,t\), gives \(M^2\ge LR\) for the outer row. Independently, all three eliminations agreed with Ptolemy on 7,800 complete outer rows.

**Where the extension stops.** A partial left mark can occur on a length-one walk as well as a zero walk, so forcing it need not leave one Ferrers shape. This is a genuine obstruction to the proposed *proof*, not to log-concavity. For example, take \((15,17,18,24,25,57)\) with powers \((1,2,3,1,2,3)\). Ptolemy gives the two-variable slice, after removing Laurent base \((-7,-6,3,-5,4,-2)\),
\[
(1+X)^5(363+45X+78Y+10XY),\qquad (X,Y)=(03,36).
\]
Its Rayleigh difference at the origin is \(45\cdot78-363\cdot10=-120\): the joint-stability extension is false, but neither coordinate row violates the conjecture. Across the 159 central support/direction pairs outside the constant/right-only certificate, the selected degree-\(\ge9\) products gave **169,903 complete Ptolemy rows** and no violation. The evidence favors log-concavity in this seed; it is not an all-powers certificate for those remaining pairs or a decision of the full \(A_6\) statement.
