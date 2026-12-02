```python
from functools import lru_cache
from itertools import product
from math import comb, factorial
from collections import defaultdict

# Try to exclude the entire proposed family, not just the sampled rays.
# Compute G=A+(a+b)B+abC. Test the quartic discriminant in q-2,a,b.
h = (0, 1, 1, 1, 2)
yr = (0, 1, 1, 2)
base = [(d,c,y) for d,c,y in product(range(8),range(5),range(4))
        if 0 <= d-h[c] <= 5]
br = [d+yr[y] for d,c,y in base]
covers = [[] for _ in base]
below = [[] for _ in base]
for j,(d,c,y) in enumerate(base):
    for i,(l,e,v) in enumerate(base):
        if not (e == 0 or e == c or c == 4):
            continue
        if not (v == 0 or v == y or y == 3):
            continue
        n,k = d-h[c],l-h[e]
        if not 0 <= k <= n or h[e] > h[c]:
            continue
        w = (n,k,(h[c]-h[e])*k+2*int(v==2 and y==3),int(e==3 and c==4))
        below[j].append((i,w))
        if br[i]+1 == br[j]:
            covers[i].append(j)

def template(mask):
    masks = [m for m in range(4) if not m & ~mask]
    rank = {}
    for i,(d,c,y) in enumerate(base):
        for m in masks:
            best = 0
            for v,w in product((1,4) if m&1 else (0,), (2,4) if m&2 else (0,)):
                u = v|w
                gain = (0,int(c not in (1,4)),int(c not in (2,4)),2-h[c])[u&3]
                best = max(best,gain+int(bool(u&4) and y in (0,2)))
            rank[i,m] = br[i]+best
    flats = sorted((r,i,m) for (i,m),r in rank.items()
                   if all(rank[j,m]>r for j in covers[i])
                   and all(rank[i,m|b]>r for b in (1,2) if mask&b and not m&b))
    bybase = defaultdict(list)
    rows = []
    for idx,(r,j,m) in enumerate(flats):
        row = []
        for i,w in below[j]:
            for p,l,small in bybase[i]:
                if not small & ~m:
                    assert l < r
                    row.append((p,r-l,w))
        rows.append((r,row))
        bybase[j].append((idx,r,m))
    assert flats[0][0]==0 and flats[-1][0]==9
    return rows

templates = list(map(template,(0,1,3)))

def corners(q):
    @lru_cache(None)
    def gb(n,k):
        if k==0 or k==n:
            return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)
    @lru_cache(None)
    def weight(w):
        n,k,e,f = w
        return gb(n,k)*q**e*(q-1)**f
    def compute(rows):
        F = []
        for r,row in rows:
            if r==0:
                F.append([1,0,0,0,0])
                continue
            sums = [[0]*5 for _ in range(r+1)]
            for p,d,w in row:
                n = weight(w)
                for k,v in enumerate(F[p]):
                    sums[d][k] += n*v
            f = [0]*5
            hh = [0]*5
            for d in range(1,r+1):
                sign = (-1)**d
                for k,v in enumerate(sums[d]):
                    for j in range(k,min(4,k+d)+1):
                        f[j] -= sign*v
                    if k+d<=4:
                        hh[k+d] += sign*v
            F.append(f)
        H = [x+y for x,y in zip(f,hh)]
        g = []
        for i in range(5):
            g.append(H[i]-sum(c*comb(8-2*j,i-j) for j,c in enumerate(g)))
        return g
    A,L,M = map(compute,templates)
    assert A[0]==q**23
    return [A, [y-x for x,y in zip(A,L)],
            [x-2*y+z for x,y,z in zip(A,L,M)]]

# Coefficients of an integral polynomial from values at 0,...,d.
def power(vals):
    vals = list(vals)
    h = []
    while vals:
        v,r = divmod(vals[0],factorial(len(h)))
        assert r==0
        h.append(v)
        vals = [y-x for x,y in zip(vals,vals[1:])]
    p = [h[-1]]
    for j in reversed(range(len(h)-1)):
        p = [h[j]-j*p[0]]+[p[i-1]-j*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

def ev(p,x):
    v = 0
    for c in reversed(p):
        v = x*v+c
    return v

# At each Boolean corner, flags project to weak flags of the old flats,
# with only finitely many mask histories. Thus flag counts are O(q^23):
# the old maximal-flag count has degree binom(7,2)+2. The Gaussian
# transition counts make every corner polynomial, so degree <= 23.
samples = [corners(q) for q in range(2,27)]
P = [[power(s[c][i] for s in samples[:24]) for i in range(5)] for c in range(3)]
assert all(ev(P[c][i],24)==samples[24][c][i] for c in range(3) for i in range(5))
assert samples[0][2]==[4194304,323457536,2554903392,3239183100,365252220]
print("A,B,C at q=2:",samples[0],flush=True)
for i in (0,4):
    print("endpoint gamma",i,"(degree, min coefficient, constant) for A,B,C:",
          [(max(j for j,v in enumerate(p[i]) if v),min(p[i]),p[i][0]) for p in P],
          flush=True)

def disc(g):
    e,d,c,b,a = g
    I = c*c-3*b*d+12*a*e
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    val,rem = divmod(4*I**3-J**2,27)
    assert not rem
    return val

# First use independent mixture weights u,v: G=A+uB+vC.
# Its discriminant has total mixture degree <=6 and q-degree <=138.
T = defaultdict(list)
for n in range(139):
    A,B,C = [[ev(f,n) for f in p] for p in P]
    rows = [power(disc([x+u*y+v*z for x,y,z in zip(A,B,C)])
                  for u in range(7)) for v in range(7)]
    for i in range(7):
        col = power(row[i] for row in rows)
        assert not any(col[7-i:])
        for j,c in enumerate(col[:7-i]):
            T[i,j].append(c)
T = {ij:power(v) for ij,v in T.items()}
U = defaultdict(lambda:[0]*139)
for (i,j),p in T.items():
    for k in range(i+1):
        col = U[k+j,i-k+j]
        for n,c in enumerate(p):
            col[n] += comb(i,k)*c

def summarize(name,V):
    neg = [(i,j,n,v) for (i,j),p in V.items() for n,v in enumerate(p) if v<0]
    pos = [(i,j,n,v) for (i,j),p in V.items() for n,v in enumerate(p) if v>0]
    print(name, "positive,negative:",len(pos),len(neg),
          "constant:",V[0,0][0],"q-2 degree:",max(a[2] for a in pos+neg),
          "first negative:",neg[:1],flush=True)

summarize("disc(q-2,u,v)",T)
summarize("disc(q-2,a,b)",U)
# Cross-check interpolation and the substitution away from the sample cube.
A,B,C = corners(149)
a,b = 17,11
assert disc([x+(a+b)*y+a*b*z for x,y,z in zip(A,B,C)]) == sum(
    ev(p,147)*a**i*b**j for (i,j),p in U.items())
print("Independent held-out q=149,a=17,b=11: matched",flush=True)
```
