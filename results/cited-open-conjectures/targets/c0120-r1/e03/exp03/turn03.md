```python
from itertools import product
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction

E = [64**i for i in range(8)]
def pack(a):
    return sum(x*e for x,e in zip(a,E))
def unpack(k):
    a = []
    for _ in E:
        x = (k+32)%64-32
        a.append(x)
        k = (k-x)//64
    assert k == 0
    return tuple(a)

edges = [(i,j) for i in (0,2,4,6) for j in (i-1,i+1) if 0<=j<8]
F = []
for lo,hi in [(1,5),(1,7),(3,7),(3,8)]:
    I = set(range(lo-1,hi))
    b = [-int(i in I) for i in range(8)]
    for i,j in edges:
        b[i] += j in I
    terms = []
    for mask in range(1<<len(I)):
        S = {i for i in I if mask & (1<<(i-lo+1))}
        if any(i in S and j in I-S for i,j in edges):
            continue
        a = b.copy()
        for i,j in edges:
            a[i] -= j in S
            a[j] += i in S
        terms.append(tuple(a))
    F.append(terms)
print("factor sizes",list(map(len,F)),flush=True)

def unit():
    return [{0:1},{},{},{},{},{}]
def multiply(A,B):
    C = [{} for _ in range(6)]
    for i,a in enumerate(A):
        for j in range(6-i):
            if not a or not B[j]:
                continue
            c = C[i+j]
            for u,x in a.items():
                for v,y in B[j].items():
                    k = u+v
                    c[k] = c.get(k,0)+x*y
    return C

def ev(a,m):
    return sum(x*comb(m,k) for k,x in enumerate(a) if k<=m)
@lru_cache(None)
def values(a):
    return tuple(ev(a,i) for i in range(11))
@lru_cache(None)
def certificate(l,c,r):
    row = [y*y-x*z for x,y,z in zip(values(l),values(c),values(r))]
    dif = []
    while row:
        dif.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    lead = next((x for x in reversed(dif) if x),0)
    if lead<0:
        m = 1
        while ev(c,m)**2 >= ev(l,m)*ev(r,m):
            m *= 2
        return lead,-1,m
    s = 0
    while min(dif)<0:
        if dif[0]<0:
            return lead,-1,s
        dif = [x+y for x,y in zip(dif,dif[1:]+[0])]
        s += 1
    return lead,s,None

def test(w):
    P,v = unit(),0
    for f in F:
        scores = [sum(x*y for x,y in zip(a,w)) for a in f]
        h0 = min(scores)
        assert scores.count(h0)==1
        b = pack(f[scores.index(h0)])
        v += b
        T = [{} for _ in range(6)]
        for a,h in zip(f,scores):
            if h-h0<=5:
                u = pack(a)-b
                T[h-h0][u] = T[h-h0].get(u,0)+1
        P = multiply(P,T)
    assert P[0]=={0:1}
    P[0] = {}
    power = unit()
    A = {}
    for k in range(6):
        for layer in power:
            for u,c in layer.items():
                if u not in A:
                    A[u] = [0]*6
                A[u][k] = c
        if k<5:
            power = multiply(power,P)
    A = {u:tuple(a) for u,a in A.items()}
    zero = (0,)*6
    cmpdeg,signs,shifts = Counter(),Counter(),Counter()
    best = None
    for u,l in A.items():
        for j,e in enumerate(E,1):
            r = A.get(u+2*e)
            if r is None:
                continue
            c = A.get(u+e,zero)
            dl,dc,dr = (max((k for k,x in enumerate(a) if x),default=-1) for a in (l,c,r))
            cmpdeg[(2*dc>dl+dr)-(2*dc<dl+dr)] += 1
            lead,s,m = certificate(l,c,r)
            signs[(lead>0)-(lead<0)] += 1
            shifts[s] += 1
            if m is not None:
                delta = unpack(u+e)
                alpha = tuple(m*x+y for x,y in zip(unpack(v),delta))
                print("WITNESS w,v,delta,j,m,alpha,coeffs",w,unpack(v),delta,j,m,alpha,
                      tuple(ev(a,m) for a in (l,c,r)),flush=True)
                return False
            if 2*dc==dl+dr:
                R = Fraction(c[dc]**2*factorial(dl)*factorial(dr),
                             l[dl]*r[dr]*factorial(dc)**2)
                if best is None or R<best[0]:
                    best = (R,unpack(u+e),j,(l,c,r))
    print("w,v,offsets,pairs,degree comparisons,D leading signs,certificate shifts,best limit:",
          w,unpack(v),len(A),sum(signs.values()),dict(cmpdeg),dict(signs),dict(shifts),best,flush=True)
    return True

for w in [(0,1,-1,0,0,1,-1,0),(0,-1,1,0,0,-1,1,0),(0,1,1,0,0,1,1,0)]:
    if not test(w):
        break
```
