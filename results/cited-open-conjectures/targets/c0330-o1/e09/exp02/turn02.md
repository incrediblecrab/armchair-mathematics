REPORT:

**The failed-edge certificate works for every \(s\ge4\).** In every reduced deficit layout with column complement \(\{ab,ac\}\), one of three explicit missing edges fails the common-\(K_s\) test. This excludes the branch without assuming the row graph is connected. It does not settle the conjecture outside this branch.

The exact computation checked 80,538 labelled local configurations for \(s=4\), 148,428 for \(s=5\), and 252,232 for \(s=6\). For each \(s\), exactly six configurations passed both column–row tests. In all six, the marked row pair had exactly \(s-1\) common neighbors. **Zero configurations passed all three tests.**

The certificate extends to all \(s\) as follows. Repairing a root–row nonedge requires an \(s\)-clique among the \(s+2\) columns, so each row’s missing-column mask lies in a two-vertex cover of \(\{ab,ac\}\). Each row’s row-degree is at least its mask size, since its complement degree cannot exceed the root’s degree \(d\). Thus the deficit inequality gives
\[
d\le q-b_H\le q/2\le d.
\]
Equality forces every mask to be a two-vertex cover and every row-degree to be exactly two.

Choose distinct isolated columns \(z,w\). Neither is universal in the reduced host, so choose rows \(y_z,y_w\) masking them. Their masks must be \(\{a,z\}\) and \(\{a,w\}\), respectively. Test the missing edges \(ay_z\) and \(ay_w\). For \(ay_z\), the common columns are exactly the \(s-2\) columns outside \(\{a,b,c,z\}\), and the root is not a common neighbor. A common \(K_s\) therefore needs **both** row neighbors of \(y_z\): they must be adjacent and both see \(a\). The only mask avoiding \(a\) is \(\{b,c\}\). Hence passing forces a triangle component whose only row masking \(a\) is \(y_z\).

If either test fails, its edge cannot create a new target copy: every target edge belongs to a \(K_{s+2}\). If both pass, \(y_z\) and \(y_w\) lie in distinct triangle components. Then **\(y_zy_w\) is the failed edge**: its entire common neighborhood consists of the columns outside \(\{a,z,w\}\), exactly \(s-1\) vertices.
