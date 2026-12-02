```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction

# L=a+b. Expand each flag count in e_p(z_1-2,...,z_L-2), where
# z_i is the size of leg i. A chain has a unique T-prefix and W-suffix.
def gamma_rows(L):
    f = []
    for mask in range(64):
        ranks = [r for r in range(1, 7) if mask & (1 << (r-1))]
        row = [0]*7
        for split in range(len(ranks)+1):
            tr, wr = ranks[:split], ranks[split:]
            if wr and wr[0] == 1:  # no rank-one W flat
                continue
            q = tr[-1] if tr else 0
            c, k = 1, q
            for r in reversed(tr[:-1]):
                c *= comb(k, r)
                k = r
            k = q
            for r in wr:
                u = r-1
                c *= comb(L-k, u-k)
                k = u
            # The last transversal supplies e_q(z); all other choices cost c.
            for p in range(q+1):
                row[p] += c * comb(L-p, q-p) * 2**(q-p)
        f.append(row)
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                f[mask] = [v-w for v,w in zip(f[mask], f[mask ^ (1 << i)])]
    G = [[0]*4 for _ in range(7)]
    for S in range(32):
        if not (S & (S << 1)):
            for p,h in enumerate(f[63 ^ S]):
                G[p][S.bit_count()] += h
    return G

def gamma(a,b,m,n):
    L = a+b
    e = [sum(comb(a,i)*comb(b,p-i)*(m-2)**i*(n-2)**(p-i)
             for i in range(max(0,p-b),min(p,a)+1)) for p in range(7)]
    rows = gamma_rows(L)
    return tuple(sum(e[p]*rows[p][k] for p in range(7)) for k in range(4))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for par in [(6,1,2,3),(1,6,2,3),(4,3,2,100),(7,4,5,1000)]:
    g = gamma(*par)
    print("sample",par,"gamma low-to-high",g,"disc",disc(g))

# Each row p is polynomial in L of degree <=6-p: every W extension
# costs only the increase in support, and expanding e_q costs q-p.
# Hence these finite differences are an exact binomial-basis expansion
# in C(L-7,j), with nonnegative weights for every admissible L.
rows = [gamma_rows(L) for L in range(7,15)]
B = {}
for p in range(7):
    seq = [tuple(R[p]) for R in rows]
    for j in range(7-p):
        B[p,j] = seq[0]
        seq = [tuple(v-u for u,v in zip(s,t)) for s,t in zip(seq,seq[1:])]
    assert all(not any(s) for s in seq)
print("binomial basis, each row lists (p,j) and its primitive cubic")
for key,g in B.items():
    div = reduce(gcd,g)
    print(key,tuple(i//div for i in g) if div else g)

def evalscaled(g,t):
    v,w = t.numerator,t.denominator
    return sum(c*v**k*w**(3-k) for k,c in enumerate(g))

base = [g for g in B.values() if any(g)]
grid = sorted({Fraction(-u,v) for u in range(1,33) for v in range(1,65)})
neg = [t for t in grid if all(evalscaled(g,t)<0 for g in base)]
pos = [t for t in grid if all(evalscaled(g,t)>0 for g in base)]
pairs = [(u,v) for u in pos for v in neg if u<v]
if pairs:
    u,v = min(pairs,key=lambda pair:sum(abs(t.numerator)+t.denominator for t in pair))
    print("common sign separators",u,v)
    for t in [u,v,Fraction(0)]:
        vals = [evalscaled(g,t) for g in base]
        print("t",t,"scaled min,max",min(vals),max(vals))
    print("leading coefficient min,max",min(g[3] for g in base),max(g[3] for g in base))
    print("number of nonzero basis cubics",len(base),"B00",B[0,0])
else:
    print("no strict common separator pair on rational grid")
```
