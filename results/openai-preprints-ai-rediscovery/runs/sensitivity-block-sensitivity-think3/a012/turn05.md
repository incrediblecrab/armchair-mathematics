REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean accepted `UnlockOrder.reachable_iff_pair_separation` without `sorry`: for \(s\ge3\), if every rejecting input has \(a+(s-1)d\le s\) accepting neighbors counted by additions \(a\) and deletions \(d\), then accepting sets reachable by additions from a common origin are closed under intersection. Within a reachable interval, every inaccessible set contains a coordinate \(j\) but omits a coordinate \(i\) required by every reachable set containing \(j\).

`DeletionShadow.deletion_shadow_charge` also elaborated. On an accepting cube with fixed ones \(S\) and free coordinates \(U\), suppose at most \(b\) deletions reject at any accepting input. The number of coordinates in \(S\) whose deletion rejects **anywhere** on the cube is at most
\[
|\mathrm{badDel}(S)|+\sum_{k=1}^{\min(b,|U|)}\left\lfloor b/k\right\rfloor.
\]
No separate axiom audit was run.

The accepting-certificate corollary remains unverified. The next Lean step is to replace the failed `omega` in `allowance_ceiling` with `exact le_add_of_nonneg_right (Nat.zero_le _)`, rename the strong-induction branch from `h` to `ind`, and recompile. Even that corollary would not prove `P`: ordinary sensitivity does not impose the deletion price \(s-1\), and the shadow estimate does not yet bound a packing at a rejecting input.
