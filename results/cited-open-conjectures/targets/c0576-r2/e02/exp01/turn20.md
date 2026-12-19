REPORT:

**No counterexample.** On \(F_7^*\), with all 21 pair weights independent, the exact gap-two search excluded \(V>0,\ Q<0\) for \(1\le h\le10\). The symbolic charge also gives an **all-height exclusion when a heaviest plane \(T\) has at most four points after simplification**. This includes both plane types of \(F_7^*\) and every plane of the Vámos matroid. The charge remains unresolved for general rank-four matroids.

| \(F_7^*\) center | Negative orientations before closure | After integer flag closure | After exact empty- and point-flag tests |
|---|---:|---:|---:|
| Three-point plane | 2,341 | 89 | 25 |
| Four-point plane | 473,747 | 5,002 | 90 |

The last column counts **least height completions**, not arbitrary assignments or distinct matroids. All 115 had exactly \(V=0\). Feasibility decisions used rational witnesses or integer dual cuts. The remaining plane intervals follow from the star and disjoint-pair bounds on planes of size at most four. Thus the least completions are nef; increasing heights subtracts an effective boundary divisor and cannot increase the cube between nef completions.

**What makes the charge work.** Put \(S=\{K\not\subseteq T:c_K=2\}\). Say \(K\) sees a central line \(i\) if \(K\vee i\) is a plane. Let \(m_i\) count the members of \(S\) seeing \(i\), and let \(\delta_i\) indicate a pencil increment of two over \(i\). Set
\[
d'=h+1-|S|,\qquad r_i=c_i+\delta_i-m_i.
\]
The flag bounds force each pair in \(S\) to see exactly one common central line. Hence \(\sum_i\binom{m_i}{2}=\binom{|S|}{2}\), and the gap-two identity becomes the exact surface score
\[
Q=\binom{d'-1}{2}-\sum_i\binom{r_i}{2}.
\]
The subtraction of \(m_i\) matters: discarding favorable exterior contributions loses sharp cases.

More precisely, lift test heights \((k;f_i)\) from \(T\) by intersecting flats with \(T\), and call the resulting class \(F\). Polarizing the cubic gives
\[
4\Bigl(d'k-\sum_i r_i f_i\Bigr)
=\deg(D^2F)
+\sum_i\Bigl(\sum_{H\supset i,\ H\ne T}e_H^2-4\delta_i\Bigr)f_i
+\sum_{K\not\subseteq T:\,c_K=1}\Bigl(k-\sum_{i\text{ seen by }K}f_i\Bigr).
\]
The inner coefficients are nonnegative. Expanding \(D^2\) by its nef flag expressions gives stone-game pile labels: real point stars and sets of central lines visible from exterior lines. Coefficient comparison gives total pile mass \(d'\) and coverage at least \(r_i\) for move \(i\). What remains is to bound the **load** on each used label by \(d'\).

Point flags bound real-star loads. For \(|T|\le4\), a virtual label with two or more lines must be two disjoint lines \(i,j\) covering \(T\). Averaging the empty-flag bound with the contraction bound at an exterior mass point gives \(2(d'-r_i-r_j)+1\ge0\); integrality gives the required load bound. If there is no selected line disjoint from \(T\), failure would instead force both lines marked with \(c_i+c_j=h\); their marked planes would require a common exterior line of weight two, a contradiction. The paper’s stone-game theorem now gives \(Q\ge0\) when the reduced square is positive. At reduced square zero, taking \((k;f)=(d';r)\) gives \(\deg(D^2F)=0\) and \(\deg(YF^2)=0\) for every \(Y\). The Lorentz intersection form then rules out \(D^3>0\) for nonzero \(F\); if the reduced class is zero, \(Q=1\).

**Sharp example.** Label \(F_7^*\) by \(1,\ldots,7\), with planes the XOR-zero triples and their complements. For any integer \(t\ge0\), take \(a=t+7,\ T=123\), and the following nonzero heights:
\[
\begin{aligned}
&c_{12}=c_{14}=c_{24}=2,\qquad c_{23}=t+3,\\
&b_{123}=b_{2345}=t+5,\quad b_{2367}=t+3,\quad b_{1247}=4,\\
&b_{145}=b_{246}=b_{1346}=b_{1256}=2 .
\end{aligned}
\]
Integral mass witnesses were checked on all 239 strict intervals for both the seed and the increment. The central slack is \(2t+6\), the mark charge is \(t+5\), and the two exterior contributions are \(-t-2\) and **\(+1\)**. Thus \(Q=0\), while \(V=12t+36>0\). An independent exceptional-divisor Euler calculation also gave \(\chi([L_D^{-1}])=0\). Dropping just the favorable \(+1\) would give a spurious negative at every parameter.

**Limit of the result.** On a 12-point nonmodular family, three disjoint central lines visible from an exterior line of weight **zero** have reduced load \(3t+9\) against budget \(3t+7\). So bounding *every* virtual load is false. But the actual scores are \(V=4(3t+4)(3t+8)\) and \(Q=3(t+1)(t+2)>0\) for \(t\ge0\). This is an obstruction to the proof strategy, not to the conjecture. The evidence favors the gap-two hypothesis; it does not settle it for larger centers.
