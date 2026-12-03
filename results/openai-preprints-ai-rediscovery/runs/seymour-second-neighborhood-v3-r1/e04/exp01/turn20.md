REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The common-separator step works:** under the minimal-obstruction pruning hypotheses, one nonzero rational \(\alpha\ge0\), supported on the changed tails \(H\), satisfies both requested inequalities simultaneously. The remaining gap is a contradiction using \(B=M^{-1}\). The singleton inequalities alone do not give one: on the same marked triangle, two exact rational matrices pass all the tested singleton inequalities but give opposite outcomes for the two-tail test.

**Common separator.** The following is the statement of `PruneSeparation.common_on_tails`; its full Lean proof, including the rational theorem of alternatives `gordan_rat`, compiled in turn 7. Here `act N z i` is \((Nz)_i\).

```lean
theorem common_on_tails (N : I → I → ℚ) (H : Finset I) (w : I → ℚ)
    (hw : ∀ j, 0 ≤ w j) (hwN : ∀ i ∉ H, 0 < act N w i)
    (hn : ¬ ∃ x : I → ℚ, (∀ j, 0 < x j) ∧ ∀ i, 0 < act N x i) :
    ∃ α : I → ℚ, (∀ i, 0 ≤ α i) ∧ (∀ i ∉ H, α i = 0) ∧
      (∃ i ∈ H, 0 < α i) ∧ ∀ z : I → ℚ, (∀ j, 0 ≤ z j) →
        (∀ i ∉ H, 0 ≤ act N z i) → (∑ i, α i * act N z i) ≤ 0
```

The proof applies separation to the rows of \(N\) together with the identity rows. It gives \(y\ge0\), \(y\ne0\), with \(y^\top N\le0\): if all coefficients on the \(N\)-rows vanished, the identity-row coefficients would also vanish. If \(y\) vanished on \(H\), then \(y^\top Nw>0\) by strict positivity outside \(H\), contradicting \(w\ge0\). Thus \(\alpha=y|_H\), extended by zero, is nonzero. For every admissible \(z\), the discarded terms \(y_i(Nz)_i\) are nonnegative, so \(\alpha^\top Nz\le y^\top Nz\le0\).

Now let \(D=M-N\), with \(D_{ij}\le0\) outside \(H\), \(MB=I\), and \(B\ge0\). Each \(z=Be_j\) qualifies because \(Nz=e_j-Dz\) is nonnegative outside \(H\). Also, if \(z=BD\beta\ge\beta\ge0\), then \(Nz=D(\beta-z)\) is nonnegative outside \(H\). Applying the **same** \(\alpha\) gives
\[
\alpha^\top NB\le0,\qquad
\alpha^\top D\beta\le\alpha^\top DBD\beta .
\]
For \(H=\{v\}\) and \(\beta=e_u\), the reverse cut \(BDe_u\ge e_u\) therefore gives \(D_{vu}\le(DBD)_{vu}\). This specialization compiled as `MixedPruning.single_arc_mixed` in turn 1.

**Exact two-tail reduction.** For deletion of \(v\to u,w\to u\), let \(K_i\) be the exact-second targets of tail \(i\) whose sole intermediate was \(u\). Let \(L\) consist of outside vertices for which \(u\) was an exact second and **every** witness belonged to \(\{v,w\}\). Then
\[
D\beta=\beta_u(c_v e_v+c_w e_w-1_L)-\beta(K_v)e_v-\beta(K_w)e_w,
\]
where \(c_i=2\) if a two-step path from \(i\) to \(u\) survives, and \(1\) otherwise. This includes the losses at vertices that had *both* witnesses and therefore lost nothing under either singleton deletion. At most one tail coefficient drops relative to its singleton value: a drop at \(v\) requires \(v\to w\), and a drop at \(w\) requires \(w\to v\). The entry formula and witness statements compiled in turn 4 as `IncomingPrune.delta_exact`, `joint_witness_iff`, and `pair_keeps_one_tail`.

There is an exact two-dimensional test, even when the private sets overlap. Normalize \(\beta_u=1\); if \(\beta_u=0\), then \(D\beta\le0\) and \(0\le\beta\le BD\beta\) forces \(\beta=0\). Write \(s=\beta(K_v)\), \(t=\beta(K_w)\), and \(z=BDe_u-sB_{\cdot v}-tB_{\cdot w}\). Put \(A=K_v\setminus K_w\), \(E=K_w\setminus K_v\), \(C=K_v\cap K_w\). The feasible pairs are precisely those with \(z\ge e_u,\ s,t\ge0\) and
\[
s\le z(A)+z(C),\quad t\le z(E)+z(C),\quad
s-t\le z(A),\quad t-s\le z(E).
\]
For sufficiency, put \(p=\max(0,s-z(A),t-z(E))\). The inequalities give \(p\le\min(s,t,z(C))\). Distribute masses \(s-p,t-p,p\) over \(A,E,C\), respectively, proportionally to their capacities \(z_i\); a zero-capacity set needs zero mass. Set \(\beta_u=1\) and use zero elsewhere. Necessity follows by summing \(0\le\beta\le z\) on the three disjoint sets. This compiled as `TwoPrivatePools.projection` and `all_tests_iff` in turn 19.

The coefficient ratio can also be eliminated. For test pairs \((a_i,b_i)\) of the two tail evaluations, a common \(p\in[0,1]\) satisfies \(pa_i+(1-p)b_i\le0\) for all \(i\) exactly when
\[
a_i>0\implies b_i\le0,\qquad
a_i>0,\ b_j>0\implies a_i b_j\le b_i a_j .
\]
The second condition says every lower bound on \(p\) is at most every upper bound (`TwoTailRatio.ratio_iff`, turn 5). Turns 8, 10, 12 and 17 further establish that all-clean tails already pass by reverse capacity; in the one-clean, one-dirty coefficient-drop case, only the least admissible dirty share and the largest feasible private mass need testing. With no exterior losses, the dirty tail alone suffices when the clean tail has insufficient capacity and the dirty singleton column bound survives.

**Marked-cycle test.** The Paley example did not produce incompatible intervals. Of 90 ordered marked-arc/partner choices, none dropped the clean coefficient or had a dirty partner. Fifteen had exterior losses, all joint-only.

A nine-vertex example does distinguish the joint test from the singleton tests. Extend the following rows by the permutation \((012)(345)(678)\):
\[
F_0=\{1,3,4,8\},\quad F_3=\{1,4\},\quad F_6=\{0,4,5,7\}.
\]
The marked triangle is \(0\to1\to2\to0\). Delete \(0\to1,3\to1\). Tail \(0\) is clean, \(K_3=\{6\}\), and \(L=\{5,8\}\), with \(5\) a joint-only loss. Thus
\[
D\beta=\beta_1(e_0+e_3-e_5-e_8)-\beta_6e_3 .
\]

An equivariant passing matrix \(B^+\) has representative rows
\[
2B^+_{\{0,3,6\},\cdot}=
\begin{pmatrix}
4&0&1&0&1&4&1&2&0\\
1&2&1&2&0&1&0&1&2\\
0&4&0&2&0&0&0&0&2
\end{pmatrix}.
\]
Its dirty residual \(e_3^\top(DB^+-I)=(e_0+e_5+e_7)^\top/2\) annihilates \(D\beta\) for every \(\beta\), so tail \(3\) alone passes. For \(B^-\), add \(1/100\) at \((6,0),(7,1),(8,2)\). Now \(z=B^-De_1\ge e_1\), but \(z_1=1\) and \(z_6=1/100\). The clean tail has zero mixed surplus, while the dirty tail has surplus \(-1/100\). Thus a passing coefficient on tail \(3\) would have to vanish. Tail \(0\) cannot pass alone since \((DB^-)_{00}=1/2<1\). By rotation the same distinction holds around the triangle. Turn 18 checked both matrices against all singleton forward and reverse difference-form cuts and singleton mixed tests at the deleted head, using exact rational arithmetic.

**Why this does not settle \(P\).** Neither matrix is the inverse of \(M\). In fact this template cannot have a nonnegative inverse: \(S_3=\{2,5,6\}\), and rotation gives
\[
M_{3,\cdot}+M_{4,\cdot}+M_{5,\cdot}=-(e_6+e_7+e_8)^\top .
\]
Multiplying by any \(B\ge0\) leaves a nonpositive row, whereas \(MB=I\) would give \((e_3+e_4+e_5)^\top\). This also explains exactly why this template cannot pass the next computational stage: the empty retained-owner cuts there already require \(MB\ge I\).

So the singleton-only route to a marked-cycle contradiction fails, and all-clean pairs add no mixed obstruction. The exact two-tail test remains available for dirty pairs with exterior losses, but I established neither that its intervals must be incompatible for a genuine nonnegative inverse nor that a graph admitting such an inverse exists.
