REPORT:

No counterexample. In affine \(\widetilde D_4\) with \(J=\{0,1,3,4\}\), **none of the 2,648 finite-support enlargements preserved both a zero-defect start and a positive witness**. In 1,908 cases the start became positive; in the other 740, every element of \([x,w']\) had zero defect.

For the logged triple \(x=4231020134,\ z=402321020134,\ w=21024321024321020134\), the enlargement \(w'=s_3w\) raised the top length from 20 to 21. The full degrees at \((x,z,s_3x)\) changed from \((20,21,21)\) to \((24,24,24)\). Thus \(x\) gained **four** reflection neighbors rather than the one required to stay neutral. The witness survived, but \(q_{w'}(x)=3\) already detects it.

The scan covered all 4,040 labeled cosets through minimal top length 22 and found 2,792 sole-detector pairs. For each spherical detector support \(L\), I took \(w'=\max W_Lw\):

| Detector support size | Pairs | Start became positive | Start stayed zero, no positive witness |
|---:|---:|---:|---:|
| 1 | 1,040 | 960 | 80 |
| 2 | 708 | 528 | 180 |
| 3 | 744 | 408 | 336 |
| 4 | 156 | 12 | 144 |

The remaining 144 pairs, all at minimal top length 22, had full affine support, so the prescribed finite saturation does not apply. Degrees counted all reflections: four fixing the coset vertex, plus one per distinct nonfixing reflection image in the projected subword interval. Maximality was imposed only for detectors, by checking the reflected alcove itself. For every start that stayed zero, I checked **all** maximal witness lifts above it, including newly admitted ones; Lemma 6.1 then rules out nonmaximal witnesses as well.

Larger supports more often kept the start neutral, but never kept a witness with it. This enlargement mechanism is exhausted in the tested range; the result favors the assertion without proving it generally.
