```python
from fractions import Fraction
from math import comb
import sympy as sp

# Find the closest genuinely unequal-endpoint split. For n>=46 the
# preceding certificate gives g>10^-9, and C(8,n-16) gives G_n<=7^-14.
Q = 1 << 94

def above(a, p):
    h = min(p & -p, Q)
    x2, q2 = (p//h)**2, (Q//h)**2
    off2 = x2*q2
    prev, cur, last, cnt = 0, 1, 1, 0
    for v in a:
        prev, cur = cur, (x2-v*q2)*cur-off2*prev
        if cur:
            sg = 1 if cur>0 else -1
            cnt += sg != last
            last = sg
    return cnt

def gap(a, cut=None):
    a1 = a2 = 0
    b1 = b2 = Q << (max(a)+2).bit_length()
    while b1-a1>1:
        p, q = (a1+b1)//2, (a2+b2)//2
        cp = above(a,p)
        cq = cp if p==q else above(a,q)
        if cp: a1=p
        else: b1=p
        if cq>=2: a2=q
        else: b2=q
        if cut is not None and a1-b2>cut:
            return None
    return a1-b2,b1-a2

def sites(key):
    k,b,c,d,s = key
    a = [0]*(d+s+1)
    a[0],a[d],a[-1] = k,b,c
    return a

def comet(n,j):
    a = [0]*(n-2*j)
    a[0] = a[-1] = j
    return a

def winners(rows):
    cut = min(g[1] for g in rows.values())
    return {key:g for key,g in rows.items() if g[0]<=cut}

def ratio6(r):
    return (r[0]*10**6).__floor__(),(r[1]*10**6).__ceil__()

rows = {}
total = 0
for n in range(21,46):
    cw = winners({j:gap(comet(n,j)) for j in range((n-2)//2+1)})
    assert len(cw)==1
    j,G = next(iter(cw.items()))
    seed = (j,j-1,1,n-2*j-2,1)
    best = {seed:gap(sites(seed))}
    cut = best[seed][1]
    count = 0
    for k in range(2,n-3):
        for c in range(1,min(k-1,n-4-k)+1):
            for b in range(1,n-2-k-c):
                L = n-1-k-b-c
                for d in range(1,L):
                    key = (k,b,c,d,L-d)
                    count += 1
                    if key==seed: continue
                    g = gap(sites(key),cut)
                    if g is not None:
                        best[key] = g
                        cut = min(cut,g[1])
    eq = sum(comb(n-2*k-2,2) for k in range(1,(n-4)//2+1))
    assert 2*count+eq==comb(n-2,4)
    total += count
    best = winners(best)
    B = min(g[0] for g in best.values()),min(g[1] for g in best.values())
    r = Fraction(B[0],G[1]),Fraction(B[1],G[0])
    rows[n] = (r,j,list(best))
    print(n,"unequal minimizers (k,b,c,d,s)",list(best),
          "10^6 * gap/G:",ratio6(r),flush=True)

upper = min(row[0][1] for row in rows.values())
closest = {n:row for n,row in rows.items() if row[0][0]<=upper}
print("unequal orbits 21..45:",total,"global contenders:",list(closest))
assert upper < Fraction(7**14,10**9)
print("46..199 unequal ratio strictly above:",Fraction(7**14,10**9))

# Independent certificate for the closest split overall (n=22) and the
# closest with unequal endpoints: construct the integer characteristic
# polynomial and use exact real-root isolation, not matrix inertia.
x = sp.symbols("x")
X = sp.Poly(x,x,domain=sp.ZZ)
def certificate(a):
    prev,cur = X*0,X**0
    for v in a:
        prev,cur = cur,(X**2-v)*cur-X**2*prev
    e = sum(a)-len(a)
    P = cur*X**e if e>=0 else cur.exquo(X**(-e))
    assert P.degree()==sum(a)+len(a)
    roots = P.intervals(eps=sp.Rational(1,1<<112))
    ((l2,h2),m2),((l1,h1),m1) = roots[-2:]
    assert m1==m2==1 and h2<l1
    def box(lo,hi):
        return int(sp.floor(lo*(1<<72))),int(sp.ceiling(hi*(1<<72)))
    print("nonzero leaf loads:",[(i,v) for i,v in enumerate(a) if v],
          "factorization:",sp.factor(P.as_expr()))
    print("2^72 boxes for lambda1, lambda2, gap:",
          box(l1,h1),box(l2,h2),box(l1-h2,h1-l2))
    return l1-h2,h1-l2

def compare(n,key,j):
    print("certificate order",n,"split",key,"vs comet",j)
    l,h = certificate(sites(key))
    L,H = certificate(comet(n,j))
    print("certified floor,ceil of 10^9 times ratio:",
          sp.floor(10**9*l/H),sp.ceiling(10**9*h/L))
compare(22,(5,1,5,5,5),5)
for n,(_,j,keys) in closest.items():
    for key in keys:
        compare(n,key,j)
```
