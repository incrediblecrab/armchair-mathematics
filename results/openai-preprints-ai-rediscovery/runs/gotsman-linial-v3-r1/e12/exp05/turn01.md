REPORT:

For the two-point fiber class, I obtained the stronger paper bound
\[
\boxed{\displaystyle \frac B\rho\le \max\{13d-2,\;2d-1+\sqrt{n-d}\}.}
\]
The key is that if one affine coordinate mean uses at least 11 outside bits, the two support points have fixed relative orientations, even on equal-weight fibers. This establishes the requested endpoint estimate, but not `answer_P` or `answer_notP`.

**Fiber moments.** Let \(S\) be a size-\(d\) mask with nonzero coefficient \(c\). Write \(u\) for the bits in \(S\), \(y\) for the outside bits, and \(\chi_T(u)=\prod_{i\in T}u_i\). Put
\[
w_y(u)=\frac{\chi_S(u)q(u,y)}{2^d c}.
\]
These weights sum to one, and by hypothesis exactly two are nonzero for every \(y\). For \(T\subseteq S\), the moment \(M_T(y)=\sum_u w_y(u)\chi_T(u)\) is the \(\chi_{S\setminus T}\)-coefficient of \(q(\cdot,y)\) divided by \(c\). Its outside degree is at most \(|T|\). In particular \(L_i=M_{\{i\}}\) is affine.

Write the two weights as \(\lambda,1-\lambda\), with \(\lambda\ge1/2\). On a common coordinate, \(L_i\) is the common bit. On a differing coordinate, \(L_i=(2\lambda-1)u_i\), with \(u\) the endpoint of weight \(\lambda\). Since neither weight vanishes, the differing set is exactly \(D(y)=\{i:|L_i|\ne1\}\). It is nonempty. Thus some \(L_i=0\) exactly on equal-weight fibers. Otherwise the larger endpoint is \((\operatorname{sgn}L_i)_i\), the other flips \(D(y)\), and any differing coordinate determines \(\lambda=(1+|L_i|)/2\).

Let \(g\) be the ternary sign of \(q\), zero off support. In the log's notation, \(B_j=\Pr[g\ne0,\ g\ne g^{\oplus j}]\), so \(B_j/\rho\le1\). For an outside bit this ratio is at most the probability over \(y\) that the fiber's ternary sign table changes: every fiber has the same support density \(\rho=2/2^d\).

**Few inputs per mean.** Let \(k\) be the maximum number of nonzero slopes in an \(L_i\), and freeze the union \(U\) of their inputs, of size at most \(dk\). On an unequal-weight slice the entire table is now fixed by the recovery above. On an equal-weight slice, \(D\) is fixed; choose an anchor \(a\in D\). For \(i\in D\setminus\{a\}\), the two endpoints have the same product \(u_a u_i\), so this product equals \(M_{\{a,i\}}\). These moments determine the endpoint with \(u_a=1\), and hence both endpoints. They determine the sign table too, since both weights are positive and the sign on support is \(\operatorname{sgn}(c)\chi_S(u)\).

Each such moment on the slice is Boolean-valued and has degree at most two, so its influence is at most two. Indeed for \(H=\sum_A h_A\chi_A\) valued in \(\{\pm1\}\), orthogonality gives \(\Pr[H\ne H^{\oplus j}]=\mathbb E[(H-H^{\oplus j})^2]/4=\sum_{A\ni j}h_A^2\). Thus \(I(H)\le2\sum_A h_A^2=2\) in degree two. A union bound over the moments, followed by averaging over the frozen bits, gives
\[
B/\rho\le d+dk+2(d-1).
\]
This gives \(13d-2\) for \(k\le10\).

**Many inputs force rigidity.** The useful cancellation fact is: if an affine \(L\) has \(s>2r\) nonzero slopes, \(\deg R\le r\), and \(LR=0\) on the cube, then \(R=0\) on the cube. Indeed, at any vertex with \(R\ne0\) we have \(L=0\). At least \(\lceil s/2\rceil\) of the nonzero slope-times-bit terms there have the same sign. Flipping any nonempty subset of those bits moves \(L\) strictly away from zero. On the subcube they span, \(R\) is therefore supported just at the original vertex. Its full-mask coefficient on that subcube is nonzero, contradicting the degree bound.

Now take \(L_a\) with \(k\ge11\) slopes. For every \(i\), the following product vanishes pointwise:
\[
(L_a-1)(L_a+1)(L_i-1)(L_i+1)(L_a-L_i)(L_a+L_i).
\]
Indeed, if both coordinates differ between endpoints, their means have the same absolute value; otherwise one mean is \(\pm1\).

Suppose \(L_i\) is not everywhere unit-valued. Freeze its inputs at an assignment giving \(L_i=t\notin\{\pm1\}\). Then \(L_a\) can take only the four values \(\pm1,\pm t\). An affine form with \(h\) free nonzero slopes takes at least \(h+1\) values, by flipping the bits successively in the increasing direction. Hence at most three inputs of \(L_a\) are free, and \(L_i\) has at least \(k-3\) slopes.

Apply cancellation to the product, deleting \(L_a-1,L_a+1\) in order: the remaining degrees are at most five and four. Next delete \(L_i-1,L_i+1\): the remaining degrees are at most three and two, and \(k-3\ge8\). Of the last two factors, one has at least \(k/2\) slopes since their sum is \(2L_a\). Cancelling it leaves the other identically zero. Consequently every \(L_i\) is either everywhere unit-valued or identically \(\sigma_iL_a\) for a fixed \(\sigma_i\in\{\pm1\}\).

If \(L_a\) ever took a unit value, all means there would be unit-valued, contradicting the existence of two distinct endpoints. So the differing set \(D\) is fixed and consists precisely of the means \(\sigma_iL_a\). For \(i\in D\setminus\{a\}\), \(M_{\{a,i\}}\) is the common product \(u_au_i\) of the two endpoints, whence
\[
L_i=M_{\{a,i\}}L_a=\sigma_iL_a.
\]
Cancellation with \(r=2\) gives \(M_{\{a,i\}}=\sigma_i\) everywhere. This fixes the relative orientations without dividing by \(L_a\), so it includes midpoint fibers.

Each common coordinate uses at most one outside bit, since its affine mean takes only two possible values. Charge their input union at cost at most \(d-|D|\). On every other outside flip the two locations, labeled by \(u_a=\pm1\), stay fixed. Their weights are \((1\pm L_a)/2\), so the remaining contribution to \(B/\rho\) is bounded by the **average** of the influences of \(\operatorname{sgn}(1+L_a)\) and \(\operatorname{sgn}(1-L_a)\): conditional on support, each location has probability \(1/2\).

Each affine threshold has influence at most \(\sqrt{k}\). After reorienting its inputs it is monotone, so conditioning on all but bit \(j\) gives \(\Pr[H\ne H^{\oplus j}]=\mathbb E[y_jH]\). Summing and applying Cauchy–Schwarz gives \(I(H)\le\sqrt{\mathbb E(\sum_j y_j)^2}=\sqrt{k}\), summing over the \(k\) inputs. Including the mask bits gives \(B/\rho\le d+(d-|D|)+\sqrt{k}\le2d-1+\sqrt{n-d}\), as claimed.

The obstruction to extending this proof is specific: density \(2^d\rho=2\) gives only **mean** fiber size two. With larger and smaller fibers mixed, the six-factor identity need not hold. No Lean proof of either global theorem was obtained.
