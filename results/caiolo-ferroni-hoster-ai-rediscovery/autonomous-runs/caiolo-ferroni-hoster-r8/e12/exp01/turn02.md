REPORT:

**No counterexample.** For every deletion prefix \(k=2,\ldots,12\), the rank-14 matroid had \(H_k^*(0)>0\) and exact Sturm tuple
\[
(\deg H_k^*,\ \deg\operatorname{sqf} H_k^*,\ V(-\infty),\ V(0))=(13,13,13,0).
\]
Thus every polynomial had **13 distinct negative roots**. The second and third roots by increasing magnitude moved closer at every deletion, but did not collide.

Writing \(\rho_k\) for the third magnitude divided by the second, rational isolation gave \(\rho_2>\rho_3>\cdots>\rho_{12}\), with endpoint enclosures
\[
\begin{aligned}
121402363438053456084989&\le 10^{23}\rho_2\le121402363438053456084990,\\
121402363421346887969926&\le 10^{23}\rho_{12}\le121402363421346887969927.
\end{aligned}
\]
The control matches the reported \(k=2\) bracket. The total decrease was less than \(1.68\times10^{-10}\), leaving the minimum ratio above \(1.2140236342\), well separated from \(1\).

**Flat calculation.** I tested span at every rank: a subspace survived exactly when its retained-point count exceeded that of each of its hyperplanes. Relative to the undeleted mask, exactly \(k\) rank-one flats and \(48{,}831{,}250k\) rank-two flats lost span; none of rank three or higher did. I computed \(BH^*=R\) by summing over lower flats of each type. To count incidences across a rank jump \(d\), I descended through ambient hyperplanes before filtering for flats and divided out the intermediate multiplicity \((5^d-1)/4\).

**Exact polynomials.** The coefficients were affine in \(k\) across the tested range. The following two columns give both the control and all ten subsequent polynomials: for \(0\le i\le6\),
\[
[x^i]H_k^*=[x^{13-i}]H_k^*=A_i-(k-2)D_i.
\]

```text
i  A_i                                                                  D_i
0  565481341624098004052835497734719183426932431757450103759765625       1985360525069354564742241109343012794852256774902343750
1  10036362282902670308653429004141616083719809539616107940673828125     33564645087289502458572211150450482964515686035156250000
2  78231464831959286254329330201029530170803829982589378356933593750     251242110386222248986153520973999392077267723083496093750
3  354186296182081558268770900193501678150762074504686743806152343750    1101161695357209133573063816672909625965795109987792968750
4  1038114489500161130765517282512139590745489051365247001722341796875   3149769444400491532558382560591448085617900531308648437500
5  2078519779162192223353712083889277721446886134848871946180142109375   6204681010153389432430949072706897962650604516362702968750
6  2923261450089447871776544321233806610737473085768506096920543762500   8655556044677842942188819336504740040235785771854467337500
```

This rules out the collision hypothesis for the entire specified deletion list, not for rank-14 matroids generally.
