```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

def setup(r):
    full = (1 << (r-1))-1
    T = [tuple(i+1 for i in range(r-1) if s >> i & 1) for s in range(full+1)]
    gaps = [tuple(v-u for u,v in zip((0,)+t,t)) for t in T]
    idx = {d:i for i,d in enumerate(gaps)}
    spl = []
    for d in gaps:
        pairs = []
        for v in product(*(range(k+1) for k in d)):
            w = tuple(k-i for k,i in zip(d,v))
            pairs.append((idx[tuple(filter(None,v))],idx[tuple(filter(None,w))]))
        spl.append(pairs)
    def mul(A,B):
        return [sum(A[i]*B[j] for i,j in pairs) for pairs in spl]
    def gamma(h):
        h = h.copy()
        for i in range(r-1):
            for m in range(full+1):
                if m & (1<<i):
                    h[m] -= h[m^(1<<i)]
        g = [0]*((r-1)//2+1)
        for s in range(1<<(r-2)):
            if not (s & (s<<1)):
                g[s.bit_count()] += h[full^s]
        return g
    def line(a):
        return [0 if t and t[-1]>2 else a if 1 in t else 1 for t in T]
    def plane(q):
        N = q*q+q+1
        return [0 if t and t[-1]>3 else N*(q+1) if 1 in t and 2 in t else
                N if 1 in t or 2 in t else 1 for t in T]
    return mul,gamma,line,plane

def differences(G):
    D = G.copy()
    for ax in range(D.ndim-1):
        v = D.swapaxes(ax,0)
        for i in range(1,len(v)):
            v[i:] = v[i:]-v[i-1:-1]
    return D

def summary(p):
    return (p.flat[0],int(np.count_nonzero(p>0)),int(np.count_nonzero(p<0)),
            min(p[p>0]),sum(p.flat))

mul,gamma,line,plane = setup(7)
G = np.empty((4,2,2,4),dtype=object)
for i,j,k in np.ndindex(G.shape[:-1]):
    G[i,j,k] = gamma(mul(plane(i+2),mul(line(j+2),line(k+2))))
a,b,c,d = (differences(G)[...,i] for i in range(4))
print("Rank 7, (q-2,a-2,b-2). Matrices show each q order, columns (0,0),(1,0),(1,1); symmetry in the lines.")
for name,p in [('g0',a),('-125g(-1/5)',-125*a+25*b-5*c+d),
               ('g(-1)',a-b+c-d),('g3',d)]:
    print(name, [(p[i,0,0],p[i,1,0],p[i,1,1]) for i in range(4)])

mul,gamma,line,plane = setup(6)
active = [(i,j) for i in range(6) for j in range(6-i)]
raw = np.empty((len(active),6,11,3),dtype=object)
for A,Q in np.ndindex(6,11):
    L,P = line(2+A),plane(2+Q)
    L[0]=P[0]=0
    h = {}
    for z,(i,j) in enumerate(active):
        h[i,j] = ([1]+[0]*31 if not (i or j) else
                  mul(h[i,j-1],P) if j else mul(h[i-1,0],L))
        raw[z,A,Q] = gamma(h[i,j])
domains = []
for m,n in [(2,1),(3,0),(0,2)]:
    W = np.array([[[comb(m+u,i)*comb(n+v,j) for i,j in active]
                   for v in range(6)] for u in range(6)],dtype=object)
    G = (W @ raw.reshape(len(active),-1)).reshape(6,6,6,11,3)
    D = differences(G)
    print("rank 6 multiplicity origin", (m,n), "gamma",list(G[0,0,0,0]),
          "g0,g2 summaries",summary(D[...,0]),summary(D[...,2]))
    domains.append(D)
# Seek one small rational separation point valid throughout all the multiplicity domains.
S = sorted({Fraction(i,j) for j in range(1,33) for i in range(1,j+1)},
           key=lambda z:(z.denominator,z.numerator))
for s in S:
    u,v = s.numerator,s.denominator
    cols = [-v*v*D[...,0]+u*v*D[...,1]-u*u*D[...,2] for D in domains]
    if all(p.min()>=0 and p.flat[0]>0 for p in cols):
        print("common s:", s, "Newton summaries for -denom^2*g(-s):",
              [summary(p) for p in cols])
        break
else:
    for D in domains:
        for s in S:
            u,v = s.numerator,s.denominator
            p = -v*v*D[...,0]+u*v*D[...,1]-u*u*D[...,2]
            if p.min()>=0 and p.flat[0]>0:
                print("domain-specific s:",s,summary(p))
                break
```
