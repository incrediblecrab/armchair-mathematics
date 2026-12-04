REPORT:

**No counterexample exists in either tested family.** Every finite tree of tetrahedra and octahedra glued along triangular faces remains colorable after deleting one vertex. A pentagonal wheel with any three of its five triangular faces filled by such unpunctured trees is also colorable. The hypothesis is dead for these families; Conjecture 1.4 in general remains unresolved.

The all-heights certificate uses two interface guarantees. On a surviving triangle, prescribe three distinct port colors: every port can see at least three colors, counting its two port neighbors. On a punctured triangle, prescribe distinct colors on the surviving edge and any third color: both endpoints can see that third color **strictly inside** the patch. In both cases every nonport vertex passes the paper’s test.

The following block colorings certify closure. Label vertices from 0, with octahedral nonedges \(03,14,25\); use parent face \(012\) for nonroots and delete vertex 2 in punctured blocks. Strings give colors in increasing live-vertex order. After `/` are the supplies for the possible edge children in lexicographic edge order; `-` means that slot must be empty.

| Block | Triangle interface | Punctured edge interface | Punctured root |
|---|---|---|---|
| Tetrahedron | `0123` | `012/33` | `012/333` |
| Octahedron | `012013`, `012023`, `012031` | `01032/121`, `01223/10-` | `01023/2121`, `00123/-120`, `01203/2-01` |

For every subset of occupied child faces, at least one listed coloring works: occupied slots have distinct port colors, triangle children satisfy their corners, and edge children add the indicated color to both endpoint masks. At each forgotten vertex the exact capped degree is \(\min(3,d_{\rm block}+s)\), where \(s\) counts incident occupied slots: the block degree is at least two and each such child adds a new neighbor. There were **zero failures** on respectively \(8,8,16\) subsets for the tetrahedron and \(128,128,256\) for the octahedron. Color permutation gives every prescribed interface assignment. Rooting at a block containing the deleted vertex now proves the claim by induction, without assuming the full tables stabilize.

For the wheel, **all 10 face triples admitted 72 core colorings each** with the hub color fixed and only the triangle guarantee used. As an exact whole-table check, three tetrahedral leaves gave **7,080** labeled full colorings on consecutive faces and **7,056** on faces \(0,1,3\) in cyclic order. These counts join all three patches to the *same* wheel coloring.
