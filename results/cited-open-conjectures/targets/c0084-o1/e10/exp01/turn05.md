REPORT:

**No counterexample exists in ordinary affine \(\widetilde C_2\) (\(J=\varnothing\)).** All 166 exact Presburger feasibility queries were unsatisfiable, with no bound on length or corank.

For each top \(w\), let \(P_w=\{z\le w:q_w(z)>0\}\), and let \(\operatorname{pred}(Y)\) consist of vertices with an upward reflection edge into \(Y\). The computation formed \(S_w=P_w\cup\operatorname{pred}(P_w)\) and tested whether \(\operatorname{pred}(S_w)\setminus S_w\) was nonempty. Emptiness makes \(S_w\) a lower ideal, since every Bruhat cover is a reflection edge. Thus if \(x\le z\in P_w\), then \(x\in S_w\): either \(x\) has positive defect or an upward reflection neighbor does.

The folded \(\widetilde A_3\) rank inequalities determined an exact integer interval of reflection parameters in each of the four \(\widetilde C_2\) directions. Their cardinalities gave the degree, including downward edges; the length subtracted was intrinsic to \(\widetilde C_2\). The eight top residues and eight signed coordinate orientations were all covered. Splitting the smaller absolute translation coordinate and the difference of absolute coordinates into \(0,1,\ge2\) gave **576 charts**. The rank and length formulas were certified on the entire unbounded tails. Merging identical formulas gave 253 rectangles and 166 distinct queries.

Independent subword and reduced-word deletion checks through top length 12 covered **209 tops and 13,649 pairs**. Of 7,623 zero-defect starts, **124 had positive defect somewhere above; all 124 had a positive upward neighbor**. Thus checking \(x\) alone can fail, but lookup succeeds throughout this affine type. The computation does not decide the general infinite-type statement.
