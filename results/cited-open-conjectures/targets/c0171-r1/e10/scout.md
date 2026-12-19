I have no counterexample to \(R\ge\mathrm{rad}\). **The degree bound in hypothesis 3 rules out its paired-copy certificate for every proposed base**, without sampling or enumerating signings. The arm and cap tests remain open here.

**Two-sheet covers.** Harary’s balance criterion for signed graphs (1953) and Gross’s voltage graphs (1974) are the classical tools. The following bound is a direct calculation: if \(\Delta(B)\le9\), every induced cycle \(C\) has length \(k\le2R(B)\).

To see this, put \(x_v=\sqrt{2/d_v}\) on \(C\). Since \(x_v\le1\), we have \(x_u x_v\ge x_u+x_v-1\). Thus the cycle edges contribute at least \(\sum_{v\in C}x_v-k/2\) to \(R(B)\). Because \(C\) is induced, each \(v\in C\) has exactly \(d_v-2\) edges leaving it. These contribute at least
\[
\frac{d_v-2}{3\sqrt{d_v}}\ \ge\ 1-\sqrt{2/d_v}=1-x_v.
\]
The inequality is equality at \(d_v=2\); for \(d_v\ge3\) it follows from \(\sqrt{d_v}+\sqrt2\ge3\). No leaving edge is counted twice. Adding the contributions gives \(R(B)\ge k/2\).

Consequently every induced cycle is shorter than \(q=\lfloor2R(B)\rfloor+1\). Induced cycles span the cycle space: split any cycle with a chord into two shorter cycles. So the short cycles **always have full rank**, and a signing even on all of them cannot give a connected two-sheet cover. This rules out the proposed mechanism, not a radius certificate using other vertex pairs.

**Arms on chorded cycles.** Berge’s *Graphes et hypergraphes* (1970) gives the relevant tool: minimal transversals, or inclusion-minimal hitting sets. After fixing the optional length-two arm, each still-uncovered block vertex \(c\) gives the row
\[
S_c=\{w:\operatorname{dist}_B(c,w)=q-1\}.
\]
A unit arm must hit that row. In particular, for \(q=\mathrm{rad}(B)+2\), **the length-two arm must be rooted at a common farthest vertex of every old center**: no unit arm can cover even one old center. This pruning uses distances alone. Bare cycles give two controls for \(q=\mathrm{rad}(B)+1\) with unit arms only: on \(C_{2k}\) every vertex needs its unique antipode armed; on \(C_{2k+1}\) the two farthest vertices from each center are consecutive, so the feasible arm sets are exactly the vertex covers of the cycle.

**Layered caps.** The all-singleton cap is a ladder with \(x\) joined to both vertices of its first rung. The general cap replaces vertices along one rail by equal-neighborhood pools, so counting edges by vertex class is exact: \(m_{ij}\) edges contribute \(m_{ij}/\sqrt{d_i d_j}\), including the terminal clique’s \(\binom{b_h}{2}/d_h\) when present, with \(d_h\) the terminal pool degree. A useful check separating the two comparisons is that replacing one outside leaf by the handle changes \(R\) by exactly
\[
\frac{h-1}{2}+\frac1{\sqrt2}-\frac{1-1/\sqrt2}{\sqrt{d_x}}.
\]
The root degree stays fixed. Apply this correction at the **cap’s** root degree for the direct radius test; the path replacement has a different root degree. A negative cap-minus-path cost alone is not a counterexample.
