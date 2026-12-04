REPORT: No \(A_6\) counterexample was found in the prescribed layers. All **189,170** triples with positive endpoint product satisfied \(M^2>LR\). The scan selected centers by endpoint support, so it also tested for zero midpoints.

The table gives the least exact ratio in each scan and one attaining **Laurent** center, in seed order \((03,36,06,02,35,68)\).

| \(m\) | Direction | Triples tested | Minimum \(M^2/(LR)\) | Laurent center |
|---:|:---:|---:|---:|:---|
| 3 | \(02\) | 1,724 | \(2518569/170164\) | \((-4,-4,-4,1,1,2)\) |
| 3 | \(35\) | 1,476 | \(1399205/85082\) | \((-4,-4,-4,1,1,2)\) |
| 3 | \(68\) | 1,620 | \(20988075/1361312\) | \((-4,-3,-5,1,0,1)\) |
| 6 | \(02\) | 18,018 | \(64835456/14544279\) | \((-6,-5,-6,0,-1,1)\) |
| 6 | \(35\) | 16,857 | \(3967979528/849660435\) | \((-6,-6,-5,0,0,0)\) |
| 6 | \(68\) | 17,505 | \(524484352/115396083\) | \((-5,-5,-7,-1,-1,0)\) |
| 9 | \(02\) | 44,728 | \(9633855125/3324025504\) | \((-9,-6,-9,0,-2,0)\) |
| 9 | \(35\) | 43,207 | \(43404000267/14627684896\) | \((-8,-8,-8,0,-1,-1)\) |
| 9 | \(68\) | 44,035 | \(41830508430/14275027093\) | \((-7,-8,-9,-2,-1,0)\) |

For reproducibility, let \(x,y,z\) mark heights on \(03,36,06\), and set \(T_x=1+x+xy,\ T_y=1+y+yz,\ T_z=1+z+zx\). Exact Ptolemy expansion of \((p_{24}p_{57}p_{18})^m p_{25}p_{58}^2p_{28}^3\) gave the following central polynomial at outer heights \((u,v,w)\) on \(02,35,68\):
\[
\binom mu\binom mv\binom mw
(zx)^u(xy)^v(yz)^w
T_x^{m-v+1}T_y^{m-w+2}T_z^{m-u+3}.
\]
The scan used every distinct \((u,v,w)\in\{1,\lfloor m/2\rfloor,m-1\}^3\), comparing coefficients at the full height shifts \(\pm B^{-1}e_j\).

The smallest ratio occurred in direction \(p_{02}\) at every tested power. At \(m=9\), its exact triple was \((189185525907840,\ 341504583651000,\ 212700937402800)\). The minima decrease with \(m\), but even the closest is greater than \(2.89\), against a failure threshold of \(1\). This rules out the proposed layers as witnesses; it does not settle other layers or powers, or either target rank in general.
