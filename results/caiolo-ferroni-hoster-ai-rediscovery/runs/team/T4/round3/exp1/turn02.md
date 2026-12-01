```python
from itertools import combinations
from math import comb
import sympy as sp

q, x, z = sp.symbols("q x z")
labels = ("full", "open", "delete-C")

# Nonzero tails of the ascending coefficient lists from the incidence computation.
data = {
    (1,2,5): [
        ["-1 -1 0 0 0 1 3 2 1 1 1",
         "-3 -11 -15 -10 -14 -3 18 32 48 82 96 100 106 95 72 48 31 17 8 2",
         "-5 -28 -51 -64 -48 -3 71 183 289 381 467 525 518 488 423 321 225 145 84 41 19 5",
         "-5 -14 -16 -13 1 31 64 97 129 155 167 170 161 140 112 81 55 34 21 10 4 1"],
        ["1 2 1 1 1 1",
         "2 6 10 17 29 42 52 69 78 82 80 75 58 42 30 17 8 2",
         "3 9 26 55 95 153 223 297 362 412 440 429 394 340 272 197 133 81 41 19 5",
         "1 3 8 19 34 54 78 102 124 140 147 145 134 116 94 70 49 32 20 10 4 1"],
        ["-2 -2 3 5 5 3 -1 -9 -13 -9 -2 6 12 14 6 0 -4 -7 -7 -3 1 1 1 1 1",
         "11 11 -15 -23 -30 -29 -11 37 76 78 60 15 -47 -98 -88 -73 -37 14 44 47 39 29 17 8 2",
         "-15 -15 18 27 47 57 36 -30 -97 -147 -170 -137 -50 70 155 237 268 238 189 133 81 41 19 5",
         "3 3 -4 -8 -15 -19 -14 -3 14 39 67 90 111 119 116 100 77 54 34 21 10 4 1"]
    ],
    (2,2,4): [
        ["1 0 -1 -2 -3 -1 1 3 3 3 2 1",
         "2 3 -2 -20 -28 -19 -24 -18 0 25 67 120 141 131 114 90 60 36 17 4",
         "5 4 -37 -96 -131 -104 -31 52 178 315 458 593 643 589 496 400 292 191 110 47 11 1",
         "1 -5 -24 -35 -30 -8 33 70 107 145 176 193 185 163 135 108 80 50 26 11 3 1"],
        ["2 2 1 1 1",
         "4 5 8 20 33 41 59 72 84 90 84 71 53 35 23 13 4",
         "2 9 24 51 94 154 227 300 369 436 462 445 396 328 259 189 122 71 36 11 1",
         "2 8 18 32 48 70 102 132 150 154 142 126 114 98 76 52 32 17 8 3 1"],
        ["2 3 3 -3 -9 -13 -10 4 15 22 14 1 -10 -15 -10 -4 1 3 3 2 1",
         "5 2 -28 -28 -16 13 54 88 106 45 -39 -120 -168 -139 -54 18 57 79 81 60 36 17 4",
         "-1 -13 -3 59 65 40 -25 -114 -162 -204 -174 -109 -3 160 285 340 354 332 271 189 110 47 11 1",
         "1 3 -2 -18 -29 -32 -13 18 40 64 85 110 132 141 136 120 101 77 49 26 11 3 1"]
    ]
}
check = [
    [(74350592,750888640,1064742584,128178844),
     (68157440,698437120,996612176,120348796),
     (56363580,609178330,941415430,123993810)],
    [(27643904,351904768,567445028,76306366),
     (17825792,241000192,400496480,55241320),
     (23315040,309232050,521830785,73419615)]
]

def decode(text, degree):
    cs = list(map(int,text.split()))
    return sp.Poly.from_list(cs[::-1]+[0]*(degree+1-len(cs)), q, domain=sp.ZZ)

def disc(a,b,c,d):
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

def comparison(p):
    coeff = [c for c in p.shift(2).all_coeffs() if c]
    variations = sum((a>0) != (b>0) for a,b in zip(coeff,coeff[1:]))
    roots = p.intervals(inf=2,eps=sp.Rational(1,1000)) if variations else []
    return ("sign@2",sp.sign(p.eval(2)),"shift variations",variations,
            "zeros on [2,infty)",roots)

for h,(shape,rows) in enumerate(data.items()):
    deg = [(25,25,24,23),(23,23,23,22)][h]
    G = [[decode(s,n) for s,n in zip(row,deg)] for row in rows]
    norms = []
    print("shape",shape)
    for k,g in enumerate(G):
        assert tuple(p.eval(2) for p in g) == check[h][k]
        a,b,c,d = g
        D, den = disc(*g), b**2*c**2
        norms.append((D,den))
        print(labels[k],"disc/(g1*g2)^2 at q=2 and infinity:",
              D.eval(2)/den.eval(2),D.LC()/den.LC())
        limit = sp.factor(sum(p.LC()*x**j*(1+x)**(6-2*j)
                              for j,p in enumerate(g) if p.degree()==max(deg)))
        order = max(p.degree()-(3-j) for j,p in enumerate(g))
        split = sp.factor(sum((-1)**j*p.LC()*z**(6-2*j)
                              for j,p in enumerate(g) if p.degree()-(3-j)==order))
        print("q^(-%d) H(x) ->"%max(deg), limit,
              "; q^(-%d) H(-1+z/sqrt(q)) ->"%order,split)
    for i,j in combinations(range(3),2):
        N1,B1 = norms[i]; N2,B2 = norms[j]
        print(labels[i], "minus", labels[j],
              "raw beta(246)",comparison(G[i][3]-G[j][3]),
              "normalized discriminant", comparison(N1*B2-N2*B1),flush=True)
```
