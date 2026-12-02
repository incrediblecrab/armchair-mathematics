```python
from math import comb
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

def gamma(q, m):
    one = q**0
    A = [q**comb(i, 2) for i in range(8)]
    B = [one, one, m-1]
    gauss = [[one]]
    for i in range(1, 8):
        prev = gauss[-1]
        gauss.append([one] + [prev[a-1] + q**a * prev[a]
                              for a in range(1, i)] + [one])
    H = {}
    for i in range(8):
        for j in range(3):
            h = [A[i]*B[j]] + [0]*max(0, i+j-1)
            for a in range(i+1):
                for b in range(j+1):
                    d = i+j-a-b
                    if d < 2:
                        continue
                    w = gauss[i][a] * (m if (j,b) == (2,1) else one)
                    w *= A[i-a]*B[j-b]
                    for k, c in enumerate(H[a,b]):
                        for s in range(1, d):
                            h[k+s] += w*c
            H[i,j] = h
    h = H[7,2][:]
    G = []
    for k in range(5):
        c = h[k]
        G.append(c)
        for s in range(9-2*k):
            h[k+s] -= c*comb(8-2*k, s)
    assert not any(h)
    return G

t = sp.Symbol("t")
def sturm(g):
    P = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    R = P.exquo(P.gcd(P.diff()))
    S = R.sturm()
    def signs(at_zero):
        return [int(sp.sign(p.TC() if at_zero else (-1)**p.degree()*p.LC()))
                for p in S]
    def variations(s):
        s = [a for a in s if a]
        return sum(a != b for a,b in zip(s, s[1:]))
    left, right = signs(False), signs(True)
    return R.degree(), variations(left), variations(right), left, right

qs = [2,3,4,5,7,8,9,11,13,16,25,32,49,64,81,125,256,1024]
ms = [3,4,5,8,16,64,1001]
counts = Counter()
for m in ms:
    for q in qs:
        g = gamma(q,m)
        deg, vl, vr, sl, sr = sturm(g)
        counts[deg,vl,vr] += 1
        if (q,m) == (2,3) or vl-vr < deg:
            print("q,m =", (q,m), "G ascending =", g, "deg R =", deg,
                  "Sturm signs =", sl, sr, "variations =", (vl,vr), flush=True)
        if vl-vr < deg:
            raise SystemExit
print("grid counts (deg R,V(-inf),V(0)):", dict(counts), flush=True)

# A positive discriminant throughout the connected parameter region would
# extend the base-point root count to the entire family.
K, u, v = ring("u,v", sp.ZZ)
e,d,c,b,a = gamma(u+2,v+3)
for k,p in enumerate((e,d,c,b,a)):
    n = max(i for i,j in p)
    print("gamma", k, "q-degree", n, "leading coefficient in v=m-3:",
          sorted((j,int(z)) for (i,j),z in p.items() if i == n))
I = 12*a*e - 3*b*d + c**2
J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
D = 4*I**3 - J**2  # 27 times the quartic discriminant
for name,p in [("leading coefficient",a), ("constant coefficient",e),
               ("27*discriminant",D)]:
    neg = [(ij,int(z)) for ij,z in p.items() if z < 0]
    print(name, "shifted bidegree", (max(i for i,j in p),max(j for i,j in p)),
          "nonzero terms", len(p), "negative terms", len(neg),
          "minimum nonzero coefficient", min(p.values()),
          "constant", p.get((0,0),0), "first negatives", sorted(neg)[:3])
```
