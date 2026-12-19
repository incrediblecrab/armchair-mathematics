REPORT:

**The entire \(n=36\) free inversion-digit hypothesis is ruled out.** All 32 tested tables passed the 562-color identity test and had every cyclic-product coefficient equal to \(34!/630\). But an exact orbit count forces three incompatible congruences modulo 7 for **every** additive digit table, regardless of the bijection from colors to slot pairs. There is no counterexample from this family.

The orbit count uses a Young subgroup \(H\) of shape \(\mu=(7,6,6,6,6,3,2)\), with \(\{35,36\}\) as the last block. Let \(f(q)\) count selected even centers in the orbit \(q=gH\). Unique coverage of odd targets requires
\[
\sum_{t\text{ transposition}} f(tq)=|H|/2
\]
for every \(q\): each \(t\) maps the odd members of \(q\) bijectively onto the even members of \(tq\). This system is invertible. By Young’s rule, its eigenvalues are the transposition contents
\[
\sum_i\left[\binom{\lambda_i}{2}-(i-1)\lambda_i\right]
\]
for partitions \(\lambda\vdash36\) dominating \(\mu\). Exact enumeration gave 3,837 such shapes; the two smallest distinct contents were \(-2,1\), with no zero. Hence \(f(q)=|H|/(2\cdot630)=12{,}899{,}450{,}880{,}000\) in every orbit. Varying the physical slot pair while keeping the ordinary block pattern fixed therefore forces **each color to occur equally often within that pattern**: each matching message has exactly one even orientation of 35 and 36.

Here is the contradiction. For each \(u<v\) from \(\{7,8,9\}\), put the 24 ordinary labels outside \(\{1,\ldots,6,u,v,33,34\}\) first, in four blocks of six. Permute \(\{1,\ldots,6,v\}\) in the suffix, inserting the contiguous block \(\{u,33,34\}\) after \(k\) of those seven symbols. At a primitive seventh root \(\zeta\), uniformity requires \(\sum_m\zeta^{c(m)}=0\). The four prefix orders, the relative order of \(1,\ldots,6\), and the internal order of the inserted block give independent factors: their digit contributions depend only on their own order, up to fixed offsets. These factors have \(720\) or \(6\) terms, so none vanishes at \(\zeta\). The remaining seven terms, indexed by the position of \(v\), must therefore use every residue modulo 7 exactly once.

Writing \(v_j=A_v(j)\) and \(a=A_u(1)\) modulo 7, the computed seven exponents, up to a common shift, are:

| \(k\) | Exponents |
|---:|---|
| 0 | \(v_0,\ldots,v_6\) |
| 7 | \(v_1,\ldots,v_7\) |
| 6 | \(0,\ a+v_2,\ldots,a+v_7\) |

The first two rows force \(v_7=v_0=0\) and \(v_1\ne0\). Thus \(v_2,\ldots,v_7\) omit precisely \(v_1\); the last row forces \(a+v_1=0\). Every pair tested must satisfy
\[
A_u(1)=-A_v(1)\ne0\pmod7.
\]
The pairs \((7,8)\) and \((7,9)\) force \(A_8(1)=A_9(1)\), while \((8,9)\) forces them to be nonzero negatives. This is impossible modulo 7. The obstruction rejects the proposed construction, not unrestricted tiling of \(S_{36}\) or the conjecture in general.
