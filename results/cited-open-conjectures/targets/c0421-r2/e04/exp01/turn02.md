REPORT:

**The hypothesis holds for all 668 odd primes \(p\le 5000\).** No prime had \(S\ge n\), and none had \(D=n\). In fact, at least one third of the nonresidues survived at every tested prime. This verifies Conjecture 1.7 throughout the range and closes the \((4000,5000]\) coverage gap. It gives no counterexample and is not a proof for larger primes.

| Statistic | Exact minimum | Exact maximum | \((n,S,D)\) at maximum | Survivor \(c\), product mod \(p\) |
|---|---:|---:|---:|---:|
| \(S/n\) | \(0\) at \(p=3\) | \(13/15\) at \(p=61\) | \((30,26,16)\) | \(6,45\) |
| \(D/n\) | \(0\) at \(p=3\) | \(2/3\) at \(p=13\) | \((6,4,4)\) | \(6,1\) |

All four extrema were attained uniquely. The two maxima illustrate why the statistics differ: at \(p=61\), 26 root incidences hit only 16 nonresidues; at \(p=13\), all four incidences hit different nonresidues.

For each prime, the scan enumerated every nonresidue \(c\) and every permitted row. Starting with \(q_0=q_1=1\), it computed
\[
q_{r+1}=(r+1)^{-1}\big((2r+1)c^{r\bmod 2}q_r-rq_{r-1}\big)\pmod p
\qquad(1\le r<n).
\]
Counting zeros by column gave \((\sum n,\sum S,\sum D)=(773733,425907,327463)\), hence **446270 surviving prime–nonresidue pairs**. Both pooled ratios decreased across the five successive intervals of width 1000: \(\sum S/\sum n\) went from \(22756/37979\) to \(144194/267255\), and \(\sum D/\sum n\) from \(17118/37979\) to \(111509/267255\). No prime triggered the independent zero-remainder test.

**Gap certificates.** Each entry is `p:c:v`, where \(c\) is the least surviving nonresidue and \(v=\prod_{r=0}^{(p-1)/2}Q_r(c)\bmod p\). For each entry, \(c^n\equiv-1\pmod p\) was checked and \(v\) was recomputed using \(h_r=r!Q_r(c)\). The list covers all 119 primes in \((4000,5000]\), including all 59 congruent to \(3\bmod 4\).

```text
4001:6:1189 4003:2:2408 4007:5:1114 4013:3:2531 4019:7:139 4021:7:3408 4027:3:2968 4049:12:3480
4051:2:1615 4057:10:2033 4073:5:2248 4079:11:2640 4091:2:910 4093:7:3572 4099:2:2950 4111:7:2159
4127:5:3811 4129:13:3651 4133:7:4030 4139:2:279 4153:10:3134 4157:3:3495 4159:3:664 4177:7:2469
4201:13:2038 4211:2:1970 4217:7:898 4219:8:2047 4229:3:1149 4231:6:2327 4241:3:4169 4243:2:2270
4253:8:18 4259:2:1874 4261:7:1543 4271:7:872 4273:15:1894 4283:6:1804 4289:7:2863 4297:7:1942
4327:3:4093 4337:3:2832 4339:8:1554 4349:8:1001 4357:8:1259 4363:2:3728 4373:5:1214 4391:14:1031
4397:3:3949 4409:7:2143 4421:14:993 4423:12:3715 4441:7:24 4447:3:47 4451:6:4267 4457:3:3930
4463:7:3144 4481:12:3246 4483:2:79 4493:5:1430 4507:2:3902 4513:7:3594 4517:3:1356 4519:7:3756
4523:5:3253 4547:2:4051 4549:6:1225 4561:11:1306 4567:6:4238 4583:10:3372 4591:6:1932 4597:6:1507
4603:3:4499 4621:6:1143 4637:3:4475 4639:13:2757 4643:2:3585 4649:3:1500 4651:2:4648 4657:19:3263
4663:6:1647 4673:3:2070 4679:11:127 4691:2:3344 4703:5:324 4721:3:1444 4723:3:3192 4729:11:800
4733:3:1272 4751:19:4041 4759:3:2002 4783:3:1848 4787:5:1374 4789:6:2048 4793:3:1304 4799:7:3112
4801:7:3781 4813:6:2840 4817:3:4056 4831:6:2285 4861:7:1273 4871:19:3624 4877:3:4334 4889:3:4039
4903:3:982 4909:6:3510 4919:26:1451 4931:2:2223 4933:7:3546 4937:5:2393 4943:5:1590 4951:3:1971
4957:8:4241 4967:7:4511 4969:14:814 4973:3:3377 4987:2:457 4993:10:2260 4999:3:3341
```
