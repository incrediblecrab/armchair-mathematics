```python
import tempfile
from pathlib import Path

src = r'''
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Edge order: R0,R1,R2,V0,D0,V1,D1,cap. Bit 4*i+j denotes vertex (i,j).
E = [(4*i+j, 4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j, 4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4, 4*i+4+j) for j in range(4)]
E += [(9,11)]
BASE = (1,1,1,1, 11,11,3,3, 11,1,11,3, 3,2,1,5, 9,1,11,7,
        1,1,11,1, 1,1,1,9, 1)
MUT = range(4,28)
assert len(BASE) == len(E) == 29

def floyd(d):
    for j in range(len(d)):
        d = np.minimum(d, d[:,j,None] + d[None,j,:])
    return d

def capmetric(L):
    d = np.full((24,24), 10000, dtype=np.int32)
    np.fill_diagonal(d, 0)
    for (a,b),ell in zip(E,L):
        for p in (0,1):
            u,v = a+12*p, b+12*(p^(ell%2))
            d[u,v] = d[v,u] = ell
    d = floyd(d)
    seam = [0,1,2,3,12,13,14,15]
    return int(np.diag(d[:12,12:]).min()), tuple(map(int,d[np.ix_(seam,seam)].flat))

@lru_cache(None)
def cross_odd(sig1,sig2):
    # Min-plus closure permits arbitrarily many crossings of the seam.
    a,b = [np.array(s).reshape(8,8) for s in (sig1,sig2)]
    rot = [3,0,1,2,7,4,5,6]
    d = floyd(np.minimum(a,b[np.ix_(rot,rot)]))
    return int(np.diag(d[:4,4:]).min())

def sub(p,q): return (p[0]-q[0],p[1]-q[1])
def det(p,q): return p[0]*q[1]-p[1]*q[0]
def turn(a,b,c): return det(sub(b,a),sub(c,a))
def dot(p,q): return p[0]*q[0]+p[1]*q[1]

def hull(points):
    pts = sorted(set(points))
    if len(pts)<2: return tuple(pts)
    def half(seq):
        h = []
        for p in seq:
            while len(h)>=2 and turn(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h
    return tuple(half(pts)[:-1]+half(pts[::-1])[:-1])

TRI = hull([(F(0),F(0)),(F(1),F(0)),(F(0),F(1))])
def edges(P): return list(zip(P,P[1:]+P[:1]))
def inside(p,P):
    if len(P)<2: return p in P
    if len(P)==2:
        return turn(*P,p)==0 and min(P)<=p<=max(P)
    return all(turn(a,b,p)>=0 for a,b in edges(P))

@lru_cache(None)
def meet(P,Q):
    pts = {p for p in P if inside(p,Q)} | {q for q in Q if inside(q,P)}
    for a,b in edges(P):
        for c,d in edges(Q):
            r,s = sub(b,a),sub(d,c)
            den = det(r,s)
            if den:
                t,u = det(sub(c,a),s)/den,det(sub(c,a),r)/den
                if 0<=t<=1 and 0<=u<=1:
                    pts.add((a[0]+t*r[0],a[1]+t*r[1]))
    return hull(pts)

def swap(P): return hull((y,x) for x,y in P)
def fmt(P): return '['+', '.join('('+str(x)+','+str(y)+')' for x,y in P)+']'

MASK = np.arange(4096)
V = (MASK[None,:] >> np.arange(12)[:,None]) & 1
Z = np.array([V[a]*V[b] for a,b in E])
S = np.array([V[0]*V[2],V[1]*V[3]])
def canon(L): return tuple(min(t,11 if t%2 else 10) for t in L)
def le(A,B): return all(a<=b for a,b in zip(A,B))
def rat(x): return F(float(x)).limit_denominator(1000000)
def scale(q):
    D = lcm(*(x.denominator for x in q))
    return D,[int(D*x) for x in q]

# Each entry certifies a profile for an entire coordinatewise upper orthant.
WIT = {}
POLY = {}
stats = Counter()

class Oracle:
    def __init__(self,L):
        self.L = L
        ids = np.flatnonzero(~Z[np.array(L)==1].any(axis=0))
        self.ids = ids
        self.eq = np.vstack([np.ones(len(ids),dtype=int),V[:,ids]])
        self.b = np.array([11]+[5]*12)
        active = [i for i,t in enumerate(L) if 1<t<(11 if t%2 else 10)]
        self.ub = np.array([Z[i,ids]*(1 if L[i]%2 else -1) for i in active],
                           dtype=int).reshape(-1,len(ids))
        self.h = np.array([L[i]//2-(0 if L[i]%2 else 5) for i in active],dtype=int)

    def support(self,n):
        stats['LP'] += 1
        dx,dy = n
        c = dx*S[0,self.ids]+dy*S[1,self.ids]
        r = linprog(c,A_eq=self.eq,b_eq=self.b,A_ub=self.ub,b_ub=self.h,
                    bounds=(0,None),method='highs-ds')
        if not r.success:
            raise RuntimeError(('uncertified solver failure',self.L,n,r.message))
        nz = np.flatnonzero(r.x>0)
        D,w = scale([rat(t) for t in r.x[nz]])
        masks = self.ids[nz]
        w = np.array(w,dtype=object)
        assert all(t>=0 for t in w) and sum(w)==11*D
        assert all(t==5*D for t in V[:,masks]@w)
        ov = Z[:,masks]@w
        req = tuple(2*((int(z)+D-1)//D)+1 if t%2 else
                    max(2,2*((5*D-int(z)+D-1)//D)) for t,z in zip(self.L,ov))
        assert le(req,self.L)
        p = tuple(F(5*D-int(z),D) for z in S[:,masks]@w)
        assert inside(p,TRI)
        # Exact dual upper bound for the support of the *entire* projection.
        T,dual = scale([rat(x) for x in (*r.eqlin.marginals,*r.ineqlin.marginals)])
        v,u = np.array(dual[:13],dtype=object),np.array(dual[13:],dtype=object)
        assert all(t<=0 for t in u)
        assert all(t<=T*int(ci) for t,ci in zip(v@self.eq+u@self.ub,c))
        assert v@self.b+u@self.h == T*(5*(dx+dy)-dot(n,p))
        WIT[p,req] = (D,tuple((int(m),int(t)) for m,t in zip(masks,w) if t))
        return p

def polygon(raw):
    L = canon(raw)
    if L in POLY: return POLY[L]
    inn = {p for p,req in WIT if le(req,L)}
    outer = [TRI]+[P for M,P in POLY.items() if le(L,M)]
    oracle = Oracle(L)
    answered = {}
    def support(n):
        if n not in answered:
            p = max(inn,key=lambda p:dot(n,p)) if inn else None
            if p is None or any(dot(n,p)>max(dot(n,q) for q in P) for P in outer):
                assert p is None, ('inconsistent bounds',L,n)
            if p is None or dot(n,p)<min(max(dot(n,q) for q in P) for P in outer):
                p = oracle.support(n)
                inn.add(p)
            else:
                stats['cached support certificates'] += 1
            answered[n] = p
        return answered[n]
    for n in ((1,0),(-1,0),(0,1),(0,-1)): support(n)
    while True:
        P = hull(inn)
        for a,b in edges(P):
            x,y = sub(b,a)
            if x==y==0: continue
            t = lcm(x.denominator,y.denominator)
            i,j = int(y*t),int(-x*t)
            g = gcd(i,j)
            n = (i//g,j//g)
            if dot(n,support(n))>dot(n,a): break
        else:
            POLY[L] = P
            return P

def first_shell():
    yield 'control',BASE
    for j in MUT:
        L = list(BASE)
        L[j] += 2
        yield 'lengthen',tuple(L)
    for i in MUT:
        if BASE[i]<=2: continue
        L = list(BASE)
        L[i] -= 2
        yield 'shorten',tuple(L)
        for j in MUT:
            if i==j: continue
            L[j] += 2
            yield 'trade',tuple(L)
            L[j] -= 2

def examine(items):
    counts,classes,profiles = Counter(),Counter(),Counter()
    examples = {}
    for typ,L in items:
        og,sig = capmetric(L)
        counts[typ,og] += 1
        if og<13: continue
        P = polygon(L)
        key = (og,sig,P)
        classes[key] += 1
        examples.setdefault(key,(typ,L))
        profiles[P] += 1
    print('single cap counts (edit,odd girth):',sorted(counts.items()))
    print('control polygon:',fmt(polygon(BASE)))
    print('eligible caps, distinct polygons, witnesses, LP statistics:',
          sum(profiles.values()),len(profiles),len(WIT),dict(stats))
    for P,num in profiles.most_common(16): print('polygon',num,fmt(P))
    common = TRI
    for P in profiles:
        common = meet(meet(common,P),swap(P))
    print('common intersection over all eligible caps and their rotations:',fmt(common))
    pairs,bad = Counter(),[]
    for k1,n1 in classes.items():
        g,s,P = k1
        for k2,n2 in classes.items():
            h,t,Q = k2
            og = min(g,h,cross_odd(s,t))
            matches = bool(meet(P,swap(Q)))
            pairs[og,matches] += n1*n2
            if og>=13 and not matches and len(bad)<4:
                bad.append((examples[k1],examples[k2],og,fmt(P),fmt(swap(Q))))
    print('ordered pairs (glued odd girth,polygon intersection nonempty):',sorted(pairs.items()))
    print('eligible disjoint examples:',bad,flush=True)
'''
work = Path(tempfile.mkdtemp(prefix="square_cap_"))
(work/"cap.py").write_text(src,encoding="ascii")
print("Reusable module:",work/"cap.py",flush=True)
exec(src)
examine(first_shell())
```
