REPORT:
**No counterexample in the prescribed bulk.** All 1,372 tested coefficients \(D(m,n,d)\) were strictly positive across the 123 pairs. For every pair, the cancellation ratio attained its maximum at the lower 1% quantile. Its global maximum was \(0.08897889833061327\ldots\), so more than **91.1%** of the positive term \((g+1)B_d\) survived in every tested coefficient.

The maximum occurred at \((m,n,d)=(50,69,20)\), with \(h=13\), \(g=19\), and inclusive bulk interval \(20\le d\le30\). The exact ratio is `flux/base` below. The two full convolution coefficients independently give \(D=L-R=\text{base}-\text{flux}>0\).

```text
flux = F_20 - F_19 = 1745328922898058736457396958099231840892582056792162550748634519646688564507471887920105673077585494573814233804297071041842346326612857306864031948627703317648
base = 20 B_20     = 19615088022477535872318111976865425348122763612136599673457141736044907126178726862959499751805358924213214669358159603621122618984731048525177371813300737741960
L = [x^20] P_49 P_70 = 58698336721615572526860798944782895880783569252057158478655952394345479357720222635067841366608653031286655752525428155331387425114676448975042040944793863622120
R = [x^20] P_50 P_69 = 40828577622036095391000083926016702373553387696712721355947445177947260796048967660028447287880879601647255316971565622752107152456558257756728701080120829197808
```

I differenced Gessel’s exact cumulative counts through \(s=131\) to obtain \(P_{s,k}\), used the exact mass \((m-1)!n!\) to locate both quantiles, and checked the insertion identity against direct integer convolution at every tested degree. For gaps \(h,\lfloor3h/2\rfloor,2h\), the respective maximum cancellations were **8.537%, 8.898%, and 8.285%**. This mechanism falls well short of a sign change in the tested bulk; the result does not settle Conjecture 1.3 outside it.
