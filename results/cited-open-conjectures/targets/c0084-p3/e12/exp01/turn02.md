REPORT:

**No counterexample exists in \(E_8/D_7\) with node 1 omitted.** Across all 2,160 maximal tops, there were 1,774,821 comparable off-floor pairs \((x,w)\). Of these, 210,443 had \(q_w(x)=0\), and exactly 241 also had a positive-defect witness in \([x,w]\). **Every one of the 241 had exactly one eligible positive neighbor, and it was a Bruhat cover.** All 241 also had a reflection reaching a positive coset without landing at its maximal representative: 2,775 such upward projected labels in total. The proposed obstruction occurs, but never eliminates the detector.

The search counted all 120 reflection labels for each degree, including the 42 fixing the orbit point. Eligibility was tested at the actual endpoint by checking \(t u_a=u_{ta}\), not just comparing coset ranks. This also covers nonmaximal witnesses: maximal projection sends any \(z\in[x,w]\) to an element still in \([x,w]\) with the same full degree, by coset constancy (Lemma 6.1).

**Independently recounted near miss.** Use the paper’s numbering, with node 8 attached to 3; words act rightmost first. Let \(v=w_J\) for \(J=\{2,\ldots,8\}\), and take
\[
x=(541238654321)v,\qquad w=(42383452341238654321)v.
\]
Testing all 120 labels against the full reduced word for \(w\) gives \(\ell(x)=54\) and \(d_w(x)=\ell(w)=62\). The reflection \(s_{\alpha_3+\alpha_8}\) reaches a degree-63 endpoint of length 55, but its coset maximum has length 56, so that edge is ineligible. The **only** eligible upward neighbor is \(s_3x=(5341238654321)v\), of length 55 and full degree 63. It detects the positive defect that the ineligible edge could not certify.

Together with the floor check, this exhausts the specified quotient and favors the assertion there; it does not settle the general conjecture.
