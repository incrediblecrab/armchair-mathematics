**I have no counterexample. The symplectic-plane construction can be ruled out for all four proposed ranks:** exact lower bounds already exceed \(89/325\), without needing full class tables. For the two exceptional-group actions, I know useful pre-existing sources and tests, but not the missing-class lists from memory.

**1. \(\mathrm{Sp}(2m,2)\) on nondegenerate planes.** G. E. Wall’s 1963 paper *On the conjugacy classes in the unitary, symplectic and orthogonal groups* provides the relevant primary-decomposition method. The following are deductions from that method, not values I attribute to Wall. The key is that a stabilized nondegenerate plane has an invariant orthogonal complement. Thus an invariant plane must be a **direct summand**, not merely an invariant subspace.

Start in \(\mathrm{Sp}(4,2)\cong S_6\), using the even-weight binary permutation module modulo the all-ones vector. Three disjoint families with no invariant nondegenerate plane have masses
\[
a=\tfrac14\quad(\text{order }4),\qquad
b=\tfrac15\quad(\text{order }5),\qquad
c=\tfrac16\quad(\text{6-cycles}).
\]
The first two orders are absent from the plane stabilizer \(S_3\times S_3\). A 6-cycle has characteristic polynomial \((x^2+x+1)^2\) on this module; if it preserved a nondegenerate plane, it would have order three on both summands, contradicting its order six. These three families have mutually disjoint primary supports. Put \(s=a+b+c\).

Let \(t_m\) count only the mass from two cyclic torus types: a degree-\(2m\) irreducible eigenvalue in the torus of order \(2^m+1\), or a non-self-reciprocal degree-\(m\) eigenvalue and its dual in the torus of order \(2^m-1\). Neither type can stabilize a plane for \(m\ge3\). The fractions in the middle column are reproducible by counting eligible eigenvalues, dividing by their orbit size \(2m\) under Frobenius and inversion, then dividing by the torus order (the class centralizer).

| \(m\) | \(t_m\) | Exact lower bound for \(\delta\) |
|---:|---:|---:|
| 3 | \(1/7+1/9\) | \(t_3+1/32\) |
| 4 | \(1/15+2/17\) | \(t_4+ab+ac+bc\) |
| 5 | \(3/31+3/33\) | \(t_5+s\,t_3\) |
| 6 | \(4/63+5/65\) | \(t_6+s\,t_4+1/(7\cdot9)+abc\) |

The products count orthogonal sums with disjoint primary supports: the summands are recoverable from the element, so their centralizers multiply and there is no overcount. In rank six, \(1/(7\cdot9)\) pairs the two distinct rank-three torus types. The extra \(1/32\) in rank three comes from an 8-cycle on the even-weight binary module of length eight modulo the all-ones vector. It acts as a single Jordan block of size six, so has no plane summand; even its full \(\mathrm{GL}(6,2)\)-centralizer has order only \(32\). The smallest displayed lower bound is the rank-six one, approximately \(0.27828\), above \(89/325\approx0.27385\).

**2. \(\mathrm{Suz}\) on 1,782 vertices.** The sources I would use are Conway–Curtis–Norton–Parker–Wilson’s *ATLAS of Finite Groups* for the simple-group character table and Brouwer–Cohen–Neumaier’s *Distance-Regular Graphs* for the Suzuki graph. Its parameters \((1782,416,100,96)\) give nonprincipal adjacency eigenvalues \(20,-16\) with multiplicities \(780,1001\). This gives a way to identify the actual character constituents rather than relying on degrees alone: for a vertex permutation matrix \(P_g\), take its trace on each adjacency eigenspace. Since the simple-group action has rank three, those eigenspaces afford the two nontrivial irreducible constituents. The exact certificate is then one row per zero-trace class of the **whole** vertex module, with contribution \(1/|C_{\mathrm{Suz}}(g)|\). I do not recall those class labels reliably.

**3. \(\mathrm{Fi}_{22}<{}^2E_6(2)\).** The cheapest *ATLAS* lookup is a centralizer test, before attempting fusion: \(\mathrm{Fi}_{22}\) contains an element of order \(33\) **if and only if** an order-11 class has centralizer divisible by three. If none does, and the simple parent has two order-33 classes with centralizer \(33\), the proposed missing mass rises to
\[
\frac{72}{323}+\frac{2}{33}=\frac{3022}{10659}>\frac{89}{325},
\]
ruling out this action independently of fusion. I cannot confirm those table entries from memory. If fusion is needed, the GAP Character Table Library is the natural source, but I do not know that it stores this particular embedding. One can also work in the central cover **with the full inverse image of the stabilizer**: fixed-coset status is then constant on every central fibre, so the derangement proportion is unchanged. This permits a cover-table calculation without assuming that cover class labels descend one-to-one.
