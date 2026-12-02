```python
from math import comb

# Coefficients from the QH*=R computation, constant term first.
wheel = {
    "A-spoke": [1668, 354613, 5221457, 10914047, 1904094],
    "C-spoke": [1652, 348476, 5114732, 10669306, 1858650],
    "A-rim": [1500, 310666, 4530181, 9404178, 1631369],
    "C-rim": [1470, 302368, 4400550, 9125436, 1581811],
}
pg = {
    "A": [
        (10, [-12,0,0,0,0,30]),
        (4, [-136,-136,-307,-129,-40,649,737,1807,1629,1540,987,1160]),
        (2, [-467,-1052,-1414,-90,2174,8583,15543,24384,27626,30325,24383,18008,9529,4220]),
        (1, [-363,-688,398,4107,12353,25527,43521,60087,71858,72027,61133,43464,25812,10332,1680]),
        (1, [33,357,1233,2752,5189,8576,11976,14181,14792,13211,9607,5883,2802,672]),
    ],
    "C": [
        (10, [-13,0,0,0,0,30]),
        (4, [-148,-148,-338,-152,-59,638,725,1803,1617,1524,975,1140]),
        (2, [-509,-1152,-1581,-247,2034,8525,15507,24279,27453,29988,24006,17667,9324,4105]),
        (1, [-396,-771,324,4128,12528,25853,43758,60029,71348,71120,60051,42521,25155,10032,1620]),
        (1, [36,384,1305,2875,5351,8717,12027,14115,14612,12965,9382,5724,2715,648]),
    ],
}

# Homogenized evaluations at -infinity, -3, -1/3, -1/16, 0.
cuts = [(-1,0), (-3,1), (-1,3), (-1,16), (0,1)]
weights = [[a**i * b**(4-i) for i in range(5)] for a,b in cuts]
for name, g in wheel.items():
    print(name, [sum(c*w for c,w in zip(g,row)) for row in weights])

for name, gs in pg.items():
    certificates = []
    for j, row in enumerate(weights):
        p = [0]*16
        for w, (v, coeffs) in zip(row, gs):
            for i, c in enumerate(coeffs, v):
                p[i] += (-1)**j * w*c
        while p[-1] == 0:
            p.pop()
        # Coefficients of the oriented evaluation after q=2+t.
        shifted = [sum(comb(i,k)*2**(i-k)*p[i] for i in range(k,len(p)))
                   for k in range(len(p))]
        certificates.append((len(p)-1, min(shifted)))
    print("PG", name, "(degree, minimum shifted coefficient):", certificates)
```
