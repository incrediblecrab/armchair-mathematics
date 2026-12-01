```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
import numpy as np
import sympy as sp
from sympy.polys.rings import ring

# Compute the pointed flag profiles as actual bivariate polynomials,
# so the Newton certificate does not depend on an inferred degree bound.
R, s, t = ring("s,t", sp.QQ)

def C(a, j):
    v = R.one
    for i in range(j):
        v *= a-i
    return v/factorial(j)

def extend(code, lower):
    out = {}
    for m, h in lower:
        if m:
            for w, v in h.items():
                key = w+(code,)
                out[key] = out.get(key, 0)+m*v
    return {w:v for w,v in out.items() if v}

bot = {(1,): R.one}
pt = extend(4, [(1,bot)])
pair = [extend(7-b, [(1,bot),(2,pt)]) for b in (0,1)]

def smallflat(code, size, edges, other=()):
    return extend(code, [(1,bot),(size,pt),(edges,pair[1]),
                         (C(size,2)-edges,pair[0]), *other])

tri = [smallflat(10-b, 3, b) for b in (0,1)]
arc = [smallflat(12, 4, b, [(2*b,tri[1]),(4-2*b,tri[0])]) for b in range(3)]

def uniform_small():
    f = [bot]
    for r in range(1,6):
        code = 3*r+(2 if r==5 else 0 if r==4 else 1)
        f.append(extend(code, [(comb(6 if r==5 else r,j),f[j]) for j in range(r)]))
    return f[-1]

def profile(reg, central):
    if reg == 0:
        return uniform_small()
    k = 4+s if reg==4 else reg
    q = k-1+t if reg==4 else 3+t
    n = q*k
    if central:
        lines = [(k,q,1,0)]
        if reg>=3:
            lines.append((q*q,k,0,k*(q-1)))
    else:
        lines = [(1,q,1,0), (k-1,q+1,0,q-1+(q*(k-2) if reg==4 else 0))]
        if reg==4:
            lines.append((q,k-1,1,0))
        if reg>=3:
            lines.append((q*(q-1),k,0,q-1+((k-1)*(k-2) if reg==4 else 0)))
    rays = [(z,m) for z,m,p,e in lines if p]
    bad = sum(z*C(m,2) for z,m in rays)
    all_flats = [(1,bot),(n,pt),(bad,pair[1]),(C(n,2)-bad,pair[0])]
    triangles, arcs = C(n,3), C(n,4)
    t1 = sum(z*C(m,2)*(n-m) for z,m in rays)
    incid = sum(z*C(m,2)*C(n-m,2) for z,m in rays)
    a2 = (bad**2-sum(z*C(m,2)**2 for z,m in rays))/2
    for z,m,p,e in lines:
        triangles -= z*C(m,3)
        arcs -= z*(C(m,4)+C(m,3)*(n-m))
        incid -= z*e*C(m-1,2)
        edges = p*C(m,2)
        L = smallflat(10+p,m,edges)
        all_flats.append((z,L))
        for cross, mult in [(0,n-m-e),(1,e)]:
            if mult:
                b = C(m,2) if p else cross*(m-1)
                H = smallflat(12+2*p,m+1,edges+cross,
                              [(1,L),(b,tri[1]),(C(m,2)-b,tri[0])])
                all_flats.append((z*mult,H))
    all_flats += [(t1,tri[1]),(triangles-t1,tri[0]),
                  (a2,arc[2]),(incid-2*a2,arc[1]),(arcs-incid+a2,arc[0])]
    return extend(17, all_flats)

profiles = {(role,reg):profile(reg,role) for role in (True,False) for reg in (0,2,3,4)}
words = sorted(set().union(*(h.keys() for h in profiles.values())))

@cache
def newton(m,i):
    if not m:
        return int(i==0)
    if not 1<=i<=m:
        return 0
    return i*(newton(m-1,i)+newton(m-1,i-1))

def basis(role):
    rows = {}
    for reg in (0,2,3,4):
        h = profiles[role,reg]
        degrees = [max(u[j] for f in h.values() for u in f) for j in range(2)]
        print("symbolic degrees", "central" if role else "noncentral", reg, degrees)
        for col,w in enumerate(words):
            acc = defaultdict(int)
            for (m,n),v in h.get(w,R.zero).items():
                for i in range(m+1):
                    for j in range(n+1):
                        acc[i,j] += v*newton(m,i)*newton(n,j)
            for (i,j),v in acc.items():
                if v:
                    assert int(v)==v
                    rows.setdefault((reg,i,j),[0]*len(words))[col] = int(v)
    names = sorted(rows)
    return np.array([rows[key] for key in names],dtype=object),names

B,bn = basis(True)
D,dn = basis(False)

# Independent universal bilinear form: count paths with each rank mask,
# then apply Theorem 4.9. Delannoy(5,5)=1683 bounds each packed lane.
wbits = 12
stable = [i for i in range(128) if not i&(i<<1)]
weight = [[sum((-1)**(8-j-mask.bit_count()) for i in stable
               if i.bit_count()==j and not (i&mask)) for j in range(5)]
          for mask in range(256)]

def flag_kernel(a,b):
    grid = {}
    for i,A in enumerate(a):
        r,u = divmod(A,3)
        for j,Bb in enumerate(b):
            h,v = divmod(Bb,3)
            if (u,v) in ((0,2),(2,0)):
                continue
            Rk = r+h-(u==v==2)
            if i==j==0:
                grid[i,j] = 1
            else:
                z = sum(grid.get(pos,0) for pos in [(i-1,j),(i,j-1),(i-1,j-1)])
                grid[i,j] = z if Rk==9 else z << (wbits*(1<<(Rk-1)))
    z = grid[len(a)-1,len(b)-1]
    out = [0]*5
    for row in weight:
        m = z & 4095
        if m:
            for j in range(5):
                out[j] += m*row[j]
        z >>= wbits
    assert z==0
    return out

K = np.empty((5,len(words),len(words)), dtype=object)
for i,a in enumerate(words):
    for j in range(i+1):
        K[:,i,j] = K[:,j,i] = flag_kernel(a,words[j])
G = [B @ mat @ D.T for mat in K]
print("words and Newton matrix dimensions",len(words),G[0].shape,flush=True)

probes = [(0,1,1),(-1,32,-1),(-1,4,1),(-1,1,-1),(-32,1,1)]
for p,d,sign in probes:
    V = sign*sum(mat*p**i*d**(4-i) for i,mat in enumerate(G))
    sub = lambda a,b: [V[i,j] for i,u in enumerate(bn) for j,v in enumerate(dn)
                       if (u[0]==0)==a and (v[0]==0)==b]
    print("probe",p,d,"signed D^4 minimum",V.min(),"positive/total",(V>0).sum(),V.size,
          "minima [large-large,small-large,large-small,small-small]",
          [min(sub(a,b)) for a,b in [(False,False),(True,False),(False,True),(True,True)]],
          flush=True)

def specialize(names,q,k):
    reg = 0 if q==2 else min(4,k)
    i,j = (k-4,q-k+1) if reg==4 else (0,0 if reg==0 else q-3)
    return np.array([comb(i,a)*comb(j,b) if z==reg else 0 for z,a,b in names],dtype=object)

params = [(2,3)]+[(q,k) for q in (3,5,7,11) for k in (2,3,q+1)]
Y = sp.Symbol("y")
seen, hist = {}, Counter()
for a in params:
    for b in params:
        u,v = specialize(bn,*a),specialize(dn,*b)
        g = tuple(u@mat@v for mat in G)
        if g not in seen:
            P = sp.Poly.from_list(g[::-1],gens=Y)
            Q = P.sqf_part()
            seen[g] = (P.degree(),Q.degree(),Q.count_roots(-sp.oo,0))
        hist[seen[g]] += 1
        if a==b and a in ((2,3),(3,2),(11,12)):
            print("gamma",a,b,g)
print("distinct",len(seen),"Sturm histogram",dict(hist))
```
