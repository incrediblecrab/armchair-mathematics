Verifier confirmed a counterexample.

CONSTRUCTION:
Take n=k=1, A=[2], B=A⁻¹=[1/2], H=[1]. For each integer m≥1 set Γ=[1] and Π=[3+1/m]. If a total power cap is imposed, p=4 admits the whole sequence.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The feasible instance has infimum 3 but no optimizer. This refutes the existence assertion in (24), not the sparsity property: every feasible scalar encoder already has one nonzero entry.","certificate":"Take n=k=1, A=[2], B=A⁻¹=[1/2], and H=[1]. For Π=[π] with π≥0 and Γ=[γ], (23) gives (3/4)j=γ²(1/4−1/(1+π)), so the unique solution is j=γ²(π−3)/(3(1+π)). Thus j>0 exactly when γ≠0 and π>3. For each integer m≥1, γ=1 and π=3+1/m give j=1/(3(4m+1))>0, with trace at most 4 and tending to 3. At trace 3, j=0 for every γ, violating J≻0."}

