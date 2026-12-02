**Problem 4.9 is false.** The path \(1,\ldots,20\) with two leaves added at \(9\) and one at \(10\) is CPET, has maximum degree \(4\), and has coefficient **\(+5\)**. It does not refute 4.6. The proposed 37-vertex seed, meanwhile, misses the explicit type \((5,4^8)\).

**CPET certificate for the 23-vertex tree.** In a partition without singletons, each added leaf stays with its neighbor. The blocks are therefore intervals of the weighted path \((1^8,3,2,1^{10})\). Its allowable prefix sums are exactly \(P=\{0,\ldots,23\}\setminus\{9,10,12\}\). This finite recurrence counts *distinct types*, not cut sets:

```python
P = sorted(set(range(24)) - {9, 10, 12})
D = {0: {()}}
for j in P[1:]:
    D[j] = {tuple(sorted(q + (j-i,)))
            for i in P if i <= j-2 for q in D[i]}
assert len(D[23]) == 253
```

There are \(p(23)-p(22)=1255-1002=253\) singleton-free types, so none is missing. For a type with singletons, absorb the ones into a nonsingleton part, realize that type, then peel the required number of leaves from that block. The all-singleton type is immediate.

**Coefficient certificate from Stanley’s 1995 edge-subset expansion and path series.** Specialize \(e_2=1,\ e_3=z\), all other positive-degree \(e_i=0\), modulo \(z^2\). In degree 23, the coefficient of \(z\) is exactly the requested coefficient. Write \(H_r\) for the specialized \(X_{P_r}\). The path series gives \(H_1=0\) and, for \(s\ge1\),
\[
H_{2s}=2,\qquad H_{2s+1}=(4s-1)z.
\]
In Stanley’s expansion a singleton component contributes \(p_1=e_1=0\). Thus the tree has the same specialized sum as \(P_{23}\) with cuts at \(9,10,12\) forbidden: the surviving cut sets correspond and have identical component sizes. Forcing a cut factors the path sum. Inclusion–exclusion therefore gives
\[
[z]\bigl(H_{23}-H_9H_{14}-H_{10}H_{13}-H_{12}H_{11}
                 +H_{10}H_2H_{11}\bigr)
=43-30-46-38+76=\mathbf5.
\]
The omitted intersections contain \(H_1\) or vanish modulo \(z^2\).

**Literature lead for 4.6.** The older search terms for CPET are *arbitrarily partitionable* and *arbitrarily vertex decomposable* trees; Barth and Fournier’s *A degree bound on decomposable trees* is a relevant starting point. The cut-vertex-to-spider reduction used by Dahlberg, She and van Willigenburg explains why the proposed search is lossless at each tested order: lay the noncentral blocks from each leg tip inward, leaving the remainder for the central block. Together with the quoted one-leaf-neighbor condition, this reduces a putative counterexample to \(S(1,a,b,c)\) with \(a,b,c\ge2\). The implication is **from tree to spider**, not back. I do not know a prior result settling 4.6.

**A stronger screen for the forked family.** Apply the same branch-packing test at an *inner fork*, not just at the degree-4 vertex. In the 37-vertex seed, the fork with terminal lengths \(3\) and \(6\) forms a ten-vertex set with those two arms. For type \((5,4^8)\), no block avoiding the fork fits on the 3-arm, and at most one fits on the 6-arm. Thus at most two blocks meet those ten vertices: the fork block and one other. The two largest parts total only \(5+4=9\). This rules out the seed without computing its chromatic symmetric function.
