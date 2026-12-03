REPORT:

**No counterexample exists in affine \(G_2\).** The unbounded integer-set computation found that whenever \(q_w(x)=0\) and some \(x\le z\le w\) has positive defect, at least one upward reflection neighbor of \(x\) has positive defect. By Lemma 6.1 this also settles the corrected lookup statement for every finite parabolic quotient in this type: the detecting neighbor has the same defect as its coset maximum. This does not decide the statement in other types.

**Exact test.** Write \(w=t_{g(n\omega_1^\vee+m\omega_2^\vee)}v\), with \(n,m\ge0\). For each finite part \(h\), the translations \(p\) satisfying \(t_ph\le w\) were represented by twelve integer inequalities, one for each finite root \(\beta\). Their bounds are reconstructed from the subword interval at the anchor \(n_0=\min(n,3),\,m_0=\min(m,3)\): to the anchor’s support bound in direction \(\beta\), add
\[
\sum_{i=1}^2 c_i\max_{u\in W_0}\langle\beta,u\omega_i^\vee\rangle,
\qquad (c_1,c_2)=(n-n_0,m-m_0).
\]
An empty anchor fiber stays empty. This rule was checked against the identity and the exact right-descent recursion \(I_w=I_{ws}\cup I_{ws}s\) on 7,044 parameter templates and 84,528 finite-part fibers, with the tail parameters **unbounded**. Intersecting the resulting inequalities with each of the six affine-reflection lines gives an integer interval; summing their cardinalities gives \(d_w(x)\).

For each top, partition \(I_w\) into positives \(P\), zeros \(V\) with an upward edge to \(P\), and remaining zeros \(U\). The decisive result was **no upward edge from \(U\) to \(V\)**. Since \(U\) has no upward edge to \(P\) by definition, no ascending Bruhat chain from \(U\) can reach a positive. The check covered all 78 two-parameter families and 396 one-parameter families modulo inversion, plus all 876 distinct tops in the finite corner \(n,m<3\). Exactly 30 one-parameter families and 40 finite-corner tops admitted zeros below positives; none escaped detection.

**Independent check.** Reduced-word deletion through length 80 gave 7,777 tops and 25,655,823 comparable pairs. Of 1,874,777 zero-defect pairs, 6,586 lay below a positive; all 6,586 had a detector. The length-20 control \(w=12120121201212012121,\ x=20120121201212\) had \(|I_w|=328\) and \(d_w(x)=20\). Four upward neighbors had degree 20; exactly `201201201201212` and `212012012012012` had degree 21. Covers alone do not suffice: for \(w=21201201201212,\ x=01201\), all five covers had degree 14, while the two detecting neighbors `01201212` and `21201201` had degree 15 and length jump three.
