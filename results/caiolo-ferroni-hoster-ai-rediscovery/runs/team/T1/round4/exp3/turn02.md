```python
from itertools import product
from collections import Counter
from math import gcd, lcm
import numpy as np
import sympy as sp

# Distinct G from the flat recursion, in ascending powers.
data = """
178 262487 13834209 110801714 160118551 21625718
450 613414 31286462 245288745 348606487 46422202
1073 1350280 66222126 505467051 703383023 92013803
625 863140 43371438 333869504 465889027 60950740
1598 2095252 103394661 787264660 1089489583 141545794
1597 2093226 103258277 785936324 1087224239 141192002
3825 4747318 228497424 1710635920 2335632135 299950913
181 268492 14216848 114273464 165615230 22423648
454 621445 31805485 250088831 356368510 47573924
1082 1366747 67240101 514633634 717926447 94139642
667 943517 48342160 377997992 534486921 70742098
1649 2193577 109491070 841399602 1173584122 153536794
3893 4878119 236630038 1783145109 2448779258 316161176
453 619419 31669101 248760495 354103166 47220132
1077 1358311 66741149 510267137 711145046 93165525
668 945543 48478544 379326328 536752265 71095890
1650 2195603 109627454 842727938 1175849466 153890586
3886 4865705 235885325 1776646814 2438800826 314750857
184 274497 14599487 117745214 171111909 23221578
457 627450 32188124 253560581 361865189 48371854
1085 1372752 67622740 518105384 723423126 94937572
674 957552 49243328 386258212 547711319 72683814
1656 2207612 110392238 849659822 1186808520 155478510
3900 4892154 237531206 1791405329 2462003656 318102892
"""
G = [tuple(map(int, row.split())) for row in data.strip().splitlines()]
idx = [[0,1,1,2,3,4,5,6], [7,8,8,9,10,11,11,12],
       [7,13,8,14,15,11,16,17], [18,19,19,20,21,22,22,23]]
x = sp.Symbol("x")
def intervals(g):
    P = sp.Poly.from_list(list(reversed(g)), x, domain=sp.ZZ)
    iso = P.intervals(eps=sp.Rational(1, 10**14))
    assert len(iso) == 5 and all(m == 1 and hi < 0 for (lo, hi), m in iso)
    return [pair for pair, _ in iso]

roots = [intervals(g) for g in G]
def motion(i, j):
    if i == j:
        return "====="
    return ''.join("R" if hi < lo2 else "L" if hi2 < lo else "?"
                   for (lo, hi), (lo2, hi2) in zip(roots[i], roots[j]))

steps = [(0,1), (0,2), (1,3), (2,3)]
root_steps = Counter(motion(idx[i][b], idx[j][b]) for i,j in steps for b in range(8))
brace_steps = Counter(motion(row[b], row[b | e]) for row in idx for b in range(8)
                      for e in (1,2,4) if not b & e)
print("gamma-root motions ordered from -inf to zero; R is toward zero",
      "switches", dict(root_steps), "braces", dict(brace_steps), flush=True)
if len(root_steps) > 1:
    for b in range(8):
        print("brace mask", b, "switch motions", [motion(idx[i][b],idx[j][b]) for i,j in steps])

# Distinguish genuine relaxations from switches that create other dependencies.
# Work with Gale-dual columns in Q^6, independently of the primal rank search.
def K(a,b):
    return {tuple(sorted((i,j))) for i in a for j in b}
A, C = K((1,2,3),(4,5,6)), K((1,4,5),(2,3,7))
edges = sorted(A|C) + [(2,3),(4,5),(6,7)]
n = len(edges)
N = 1 << n
masks = np.arange(N)
pop = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
parity = 1 - 2*(pop % 2)
def rank_via_dual(s,t):
    y = [i*i - (s if i==6 else t if i==7 else 0) for i in range(8)]
    cols = []
    for i,j in edges:
        v = [0]*14
        v[2*i-2:2*i] = [i-j,y[i]-y[j]]
        v[2*j-2:2*j] = [j-i,y[j]-y[i]]
        cols.append(v)
    stress = sp.Matrix(cols).T.nullspace()
    k = len(stress)
    assert k == 6
    cols = []
    for e in range(n):
        col = [q[e] for q in stress]
        d = lcm(*(int(v.q) for v in col))
        cols.append([int(d*v) for v in col])
    dual = np.full(N, -1, dtype=np.int16)
    piv = [None]*k
    def visit(i, mask, r):
        if r == k:
            dual[mask:mask+(1<<i)] = k
            return
        dual[mask] = r
        for e in range(i):
            v = cols[e]
            for j in range(k):
                if not v[j]:
                    continue
                q = piv[j]
                if q is None:
                    d = gcd(*v)
                    piv[j] = [u//d for u in v]
                    visit(e, mask|(1<<e), r+1)
                    piv[j] = None
                    break
                a,b = q[j],v[j]
                d = gcd(a,b)
                a,b = a//d,b//d
                v = [0]*(j+1) + [a*v[h]-b*q[h] for h in range(j+1,k)]
            else:
                visit(e, mask|(1<<e), r)
    visit(n,0,0)
    assert dual.min() == 0
    return (n-k - pop + dual)[::-1]

places = [(0,0),(1,0),(0,1),(1,1)]
R = [rank_via_dual(s,t) for s,t in places]
for b in range(8):
    allowed = (1<<14)-1 | (b<<14)
    inside = (masks & ~allowed) == 0
    for p in range(4):
        assert -int(parity[inside & (R[p]==11)].sum()) == G[idx[p][b]][0]
    pairs = []
    for i,j in steps:
        d = R[j][inside]-R[i][inside]
        pairs.append((int((d<0).sum()), int((d>0).sum())))
    print("brace mask", b, "(rank drops, rank gains) in step order 00->10,00->01,10->11,01->11:", pairs)
for i,j in steps:
    lower = np.flatnonzero(R[j]<R[i])
    if len(lower):
        mask = min(map(int,lower), key=lambda m:(m.bit_count(),m))
        print("smallest new dependency", places[i], "->", places[j],
              [f"{a}{b}" for k,(a,b) in enumerate(edges) if mask>>k&1],
              "ranks", int(R[i][mask]), int(R[j][mask]))

cuts = [-sp.Rational(1,256),-sp.Rational(1,16),-sp.Rational(1,2),-sp.Integer(2)]
def cut_signs(g):
    return tuple(int(sp.sign(sum(a*z**k for k,a in enumerate(g)))) for z in cuts)
for b in range(8):
    mixed = tuple(a-u-v+w for a,u,v,w in zip(*(G[row[b]] for row in idx)))
    if any(mixed):
        print("brace mask", b, "signs of -mixed at the four common cuts:",
              cut_signs(tuple(-a for a in mixed)))
```
