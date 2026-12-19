REPORT:
None of the 16 starts is strongly 4-connected. Each passed exactly 695 of the 697 vertex-deletion checks and failed the same two types of cut. For every choice of \(x\) and \(y\), the failed separators are exactly
\[
N^+(\{0,1\})=\{2,3,4,5\}\setminus\{x\},\qquad
N^-(\{14,15\})=\{10,11,12,13\}\setminus\{y\}.
\]
Deleting the first three-vertex set leaves no arc out of \(\{0,1\}\); deleting the second leaves no arc into \(\{14,15\}\). Further arc deletions cannot repair either cut.

The full 112-arc host passed all 697 checks, and all 16 proposed compulsory arcs have the claimed separator certificates. It is the prescribed starting deletions that rule out a counterexample below every start: **zero seeded trials were eligible**, so there is no arc-minimal output or minimum \((4,4)\)-vertex count. This does not rule out other spanning subdigraphs of the host or settle the general claim.
