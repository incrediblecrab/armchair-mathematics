REPORT:

**None of the four actions is a counterexample.** The derangement proportion increases at each tested rank. Its minimum is \(67/160\) at \(m=3\), already strictly above \(89/325\). This rules out the hypothesis for \(m=3,4,5,6\); it does not settle Question 2.24.

| \(m\) | Degree | Covered \(G\)-classes: linear + new antilinear | Covered proportion \(S\) | \(\delta=1-S\) | \(325D-89|G|\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 40 | 16 + 0 | \(93/160\) | \(67/160\) | \(1\,220\,670\) |
| 4 | 1,120 | 29 + 4 | \(19703/44800\) | \(25097/44800\) | \(16\,210\,335\,600\) |
| 5 | 609,280 | 68 + 0 | \(376881/870400\) | \(493519/870400\) | \(2\,383\,360\,836\,595\,200\) |
| 6 | 302,202,880 | 121 + 24 | \(815536336063/2166190243840\) | \(1350653907777/2166190243840\) | \(5\,685\,263\,904\,338\,811\,460\,800\) |

**How the count was certified.** An element fixes a conjugate of \(\langle J\rangle\) exactly when its \(G\)-class meets \(H=N_G(\langle J\rangle)\). I enumerated conjugacy classes under \(U=U_m(2)\) in the linear stabilizer, and also in the antilinear coset when \(m\) was even. The linear class counts were \(24,60,141,324\); the two relevant antilinear counts were \(10,28\). Completeness was checked separately in each coset: the distinct orbit sizes \(|U|/|C_U(h)|\) summed to \(|U|\). Thus random selection of some representatives did not make the resulting counts statistical.

For fusion, I searched for binary isometries \(T\) satisfying \(Th=h'T\). An odd-rank \(T-I\) was **not** accepted as a \(G\)-conjugacy unless the centralizer contained an odd-rank correction. Centralizers were computed by successive vector stabilizers; \(|C_O(h)|\) was halved precisely when \(C_O(h)\) contained such a correction. The sum \(S=\sum 1/|C_G(h)|\) uses each resulting class once. At \(m=3\), an independent enumeration of all \(25\,920\) parent elements gave the same 16 covered classes and \(D=10\,854\).

**Fused image and parent centralizers.** In the certificate below, `c:words` gives one representative per comma-separated word, each with \(|C_G(h)|=c\). A word is an orthogonal direct sum of the blocks defined below; `~` selects the antilinear block alphabet for the entire word.

```text
m=3
25920:AAA 576:AD 54:ABB 108:AAB 648:BBB,BBC 48:K 18:AE
36:BD,CD 72:BE,CE 9:G,H 12:I,J

m=4
174182400:AAAA 3072:~AAAA 46080:DD 110592:AAD 648:AABB
1944:ABBB 77760:AAAB,BBBB,BBBC 192:Q 4608:AK 300:L 24:~AAB
72:DE 216:AAE,ABE,BBD,BCD 288:EE 1728:ABD,BBE,BCE 32:~AD
27:AG,BG,BH 20:~G 24:M 36:AI 144:BI,BJ,BK 15:N

m=5
25015379558400:AAAAA 35389440:ADD 1274019840:AAAD 23328:AABBB
233280:ABBBB 466560:AAABB 41057280:BBBBB,BBBBC 522547200:AAAAB
9216:AQ 147456:DK 884736:AAK 900:AL 864:AEE,BDE,CDE 2592:AABE
3456:ADE 5184:ABBE 7776:BBBD,BBCD 10368:ABBD 13824:BEE,CEE
138240:BDD,CDD 155520:AAAE 248832:BBBE,BBCE 331776:AABD
768:Y 81:ABG 162:BBG,BBH 324:AAG 33:U,Z 72:AM 144:DI,DJ
288:BM,CM,EK 432:AAI,ABI 576:BQ,CQ 864:BBK 1152:EI,EJ
3456:BBI,BBJ 13824:ABK 45:AN,BN,CN 900:BL,CL 54:EG,EH
108:DG,DH 48:V,X 33:R,S,T,W

m=6
50027557148216524800:AAAAAA 754974720:~AAAAAA 47563407360:DDD,~CCC
108716359680:AADD 136982613196800:AAAAD 2799360:AABBBB 16796160:AAABBB
123171840:ABBBBB 3135283200:AAAABB 82771476480:BBBBBB,BBBBBC
75046138675200:AAAAAB 196608:~AAH 589824:DQ,~CH 1769472:AAQ
2359296:KK 226492416:ADK 10192158720:AAAK 10800:AAL 1152:~AABB
3456:DEE,~BBC 10368:AAEE 18432:~AAAAB 20736:BBDE,BCDE 41472:ABDE,ABEE
62208:AABBE 276480:DDE,~BCC 331776:EEE,~BBB 373248:ABBBD 663552:AADE
746496:ABBBE 829440:BBDD,BCDD 933120:BBBBD,BBBCD 1327104:BBEE,BCEE
1866240:AAABE 1990656:AABBD 106168320:ABDD 119439360:BBBBE,BBBCE
1045094400:AAAAE 3822059520:AAABD 3528:b 1024:~DD 3072:n,~O
24576:~AAAD 73728:AY 486:ABBG 972:AABG 4536:GG,GH 5832:BBBG,BBBH
233280:AAAG 80:~AAG 240:~CG 3600:DL 99:AU 96:~AAF 288:DM,~CF
576:IK 864:AAM,ABM 1152:EQ,~BH 1728:BDI,BDJ 2304:EM,~BF
3456:AEI,BBQ,BCQ,BEK 4608:II,IJ 5184:AABI 6912:ADI,BBM,BCM
10368:ABBI 27648:ABQ,AEK 31104:BBBK 55296:BEI,BEJ 82944:ABBK
311040:AAAI 442368:BDK 497664:BBBI,BBBJ 2654208:AABK 56:~L
135:ABN 270:BBN,BCN 540:AAN 2700:ABL 5400:BBL,BCL 128:~AJ
72:e,~N 162:AEG 324:BDG,BDH 648:BEG,BEH 5184:ADG 63:d
96:g,~M 144:AV 192:~ABD 576:BV,BX 2304:BY 90:EN 120:~BG
180:DN 1800:EL 99:AR,AS,BR,BS,BT,BU,BW,BZ 108:GI,GJ 432:GK 63:a,c,f
```

**Block key.** Each entry lists the images of the successive \(\mathbb F_4\)-coordinate unit vectors. Read each integer in base 4, least significant digit first, with digits \(0,1,2,3\) denoting \(0,1,\omega,\omega^2\). Thus a block with \(k\) integers acts on \(\mathbb F_4^k\). Extend linearly for an unmarked word and by \(h(\omega v)=\omega^2h(v)\) for a marked word. This specifies binary matrices for every representative, including those with identical order and centralizer.

```text
Linear blocks
A:1  B:2  C:3  D:12,2  E:12,3
G:41,26,59  H:8,16,1  I:46,61,58  J:39,42,45  K:46,22,37
L:199,212,178,23  M:152,26,146,207  N:25,31,128,61  Q:198,16,69,135
R:788,503,527,716,1019  S:270,927,525,682,437  T:617,269,835,981,530
U:918,438,889,1021,405  V:437,243,59,745,563  W:639,742,812,263,324
X:736,976,928,2,8  Y:853,135,147,449,982  Z:379,69,460,878,84
a:679,2019,152,2563,3475,727  b:2199,351,1916,2597,4082,1870
c:1038,4024,2034,4072,3832,1022  d:2961,4004,1768,3832,79,2837
e:305,621,3189,2702,4018,656  f:2341,2879,908,74,449,3887
g:661,598,2950,1649,767,3112  n:2224,1777,2442,2622,3243,97

Antilinear blocks
A:1  B:4,3  C:8,2  D:27,30,63
F:54,116,147,70  G:70,32,73,79  H:79,53,216,210
J:510,388,705,880,361  L:426,1808,1119,3259,1861,3262
M:1713,880,990,1147,273,2895  N:3580,2219,108,1200,2505,1333
O:39,1671,164,2638,241,3785
```
