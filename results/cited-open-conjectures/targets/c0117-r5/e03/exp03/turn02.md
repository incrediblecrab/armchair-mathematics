REPORT:
No counterexample: all **11,900** prescribed coefficient differences \(D=[x^{i+k}](P_{m-1}P_{n+1}-P_mP_n)\) were strictly positive—6,818 for \(r=3\) and 5,082 for \(r=4\). I used complete LIS rows through size 129 from Gessel’s determinant, checked that each row summed to \(s!\), and computed the rectangle add-back \(E=A(m-1,i)F^2\) by the hook formula.

The largest \(E/D\) occurred for the rectangle \((12^4)\), at \(k=9,\ (m,n)=(45,47),\ i=8,\ d=17\). Here \(D=[x^{17}](P_{44}P_{48}-P_{45}P_{47})\) and \(E=A(44,8)F^2\), with exact values:
```text
F = 438091463242348309440
E = 24012284671027429431310951408382405122195650111696795686243203358348804865050780225117991014400
D = 20202927391647731051666238900308262944107795457955047971601723016428653926681254130686932549617488747365554326720
```

Even there, \(\lfloor D/E\rfloor=841357982733897644\): the exclusion was less than \(1.19\times10^{-18}\) of the true margin throughout the grid. For each \(r\), the maximum \(E/D\) over gaps and splits decreased strictly at every successive width (27 of 27 steps for \(r=3\), 20 of 20 for \(r=4\)). This rules out the proposed threshold mechanism on the tested grid and favors Conjecture 1.3 without proving it.
