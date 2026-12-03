REPORT:

Neither `answer_P` nor `answer_notP` is proved. The exact computations exclude a Boolean gadget with an interior fixed point \(h(p)=p\) and \(h'(p)^2>\deg(f)\) **on at most 11 inputs, or of degree at most four at any arity**. The first case left open by these tests is degree five on 12 inputs. These are computational exclusions, not Lean theorems.

**Four and five inputs.** I enumerated all \(65{,}536\) four-input tables. For five inputs, a pair of cofactors gives degree at most \(d\) exactly when both have degree at most \(d\) and their level-\(d\) Walsh coefficients agree coordinatewise: coefficients involving the split bit are half-differences of cofactor coefficients. Grouping by that signature preserves all possible Hamming-layer profiles. The exact five-input table counts for degree at most \(d=0,1,2,3,4\) were respectively
\[
2,\quad 12,\quad 552,\quad 807980,\quad 601080390.
\]
There were \(2,2,10,90,1188\) distinct profiles of those respective *minimum* degrees. None won. Testing the minimum suffices because every table with the same profile has the same \(h\).

The root test used rational polynomial arithmetic. From \(h-p\) I took the square-free part, removed endpoint roots, and removed roots shared with \(q=h'^2-d\), since equality is not a win. If \(N\) is the remaining interior root count and \(T\) the sum of \(\operatorname{sign}(q)\) there, the number of wins is \((N+T)/2\); both quantities were computed by signed Sturm remainders. The identity \(h=p\) was handled separately. Full-degree tables need no enumeration: for the output indicator \(Y\) and input Hamming weight \(J\),
\[
h'(p)=\frac{\operatorname{Cov}(Y,J)}{p(1-p)}.
\]
At a fixed point \(\operatorname{Var}(Y)=p(1-p)\) and \(\operatorname{Var}(J)=np(1-p)\), so Cauchy–Schwarz gives \(h'(p)^2\le n\).

**All arities through degree four.** For degree two, the endpoint classification in the notes suffices. For degree three, both corner sensitivities are at most six. Indeed, restrict to seven sensitive coordinates at a corner if available, and let \(F_j\) be the fraction of disagreements on layer \(j\). This is a polynomial of degree at most three in \(j\), since the layer mean of a degree-\(k\) bit monomial is \(\binom jk/\binom7k\). Interpolation gives
\[
35F_1=12F_0+28F_2-7F_5+2F_7.
\]
Here \(F_0=0\) and \(F_1=1\), but the right side is at most 30. Thus there are only \(2^2\cdot7^2=196\) choices of endpoint values and corner sensitivities, and each determines the cubic diagonal by its endpoint values and derivatives. By the degree-three junta bound one can pad to 12 inputs. Discarding candidates whose layer counts at arity 12 are infeasible, the exact root test found no win against degree three.

For degree four, I used cofactor constraints rather than treating feasible layer counts as evidence of a Boolean table. The junta bound permits padding to 32 inputs. The endpoint slopes are signed corner sensitivities of magnitude at most 16 by Markov's polynomial inequality, and \(16h(1/2)\) is integral by expanding the integer multilinear bit polynomial. The two endpoint values, two slopes, and midpoint determine the quartic. Requiring feasible layer counts on 32 inputs left **5,430 candidate diagonals**, including constants.

The cofactor pruning used the following necessary conditions. Write \(a_S=16\widehat Y(S)\), which is integral by substituting each bit as \((1-x_i)/2\), and \(H_r=\sum_{|S|=r}a_S\). For a split on coordinate \(i\), half the difference of the two scaled cofactor level-\(r\) sums is
\[
q_{i,r}=\sum_{\substack{S\ni i\\|S|=r+1}}a_S,
\qquad \sum_i q_{i,r}=(r+1)H_{r+1}.
\]
Parseval gives nonconstant energy \(E=\sum_{S\ne\varnothing}a_S^2=H_0(16-H_0)\). For each proposed split and level, the minimum squared norm of \(\binom{n-1}{r}\) integers summing to \(q_{i,r}\) lower-bounds its incidence energy at that level. For a relevant split, its total incidence energy is also at least \(8\max(1,|q_{i,0}|)\): it equals 64 times the probability the two cofactors differ, their nonzero difference has degree at most three and support at least \(1/8\), and its mean has magnitude \(|q_{i,0}|/8\). Weighting level-\(r\) incidence energies by \(1/(r+1)\) and summing over coordinates recovers \(E\).

Starting from constants, a profile not already admitted at arity \(n-1\) needs \(n\) relevant splits into previously admitted profiles. The computation rejected it only when the split sums or energy budget were impossible, even allowing fractional multiplicities of splits. Floating-point optimization proposed separating vectors; integer dot-product checks determined rejection. In total **2,520 profiles survived** the relaxation, all first admitted by arity ten. None had an interior fixed point with \(h'^2>4\). This bounds the profiles, not the number of relevant variables of every quartic.

**Higher-degree boundary.** I also bounded both signs of \(h'\) at fixed points using the Bernstein layer representation. On dyadic intervals, the computation subtracted multiples of the fixed-point equation and the linear degree constraints from the signed derivative. It then upper-bounded each resulting Bernstein coefficient over the allowed layer counts, branching on integer counts when needed. Successful bounds were checked by integer arithmetic against \(\sqrt d\), not by sampling roots. This excluded degrees five and higher through arity 11, degrees six and higher through arity 13, degrees seven and higher at arity 14, and degrees eight and higher at arity 15.

The degree-five, 12-input interval search did not finish an exclusion within its limits, and it produced no table. Thus the biased-fixed-point mechanism is ruled out in the ranges above, but no amplifying gadget or general bound was established.
