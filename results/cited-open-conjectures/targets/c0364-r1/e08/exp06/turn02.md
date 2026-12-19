```python
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Certify a dimension upper bound for the same nine-row ribbon fibers.
# H[i,j] = sum(lambda[:i]) + number of letters <= j in rows 1,...,i.
R = 9
interior = [(i,j) for i in range(1,R) for j in range(1,i)]
D = len(interior)
rh = []
for i in range(2,R+1):
    for j in range(1,i):
        rh.append(((i,j),(i-1,j-1),(i,j-1),(i-1,j)))       # nonnegativity
        rh.append(((i-1,j),(i,j),(i-1,j-1),(i,j+1)))       # ballot
for i in range(1,R):
    for j in range(1,i+1):
        rh.append(((i,j-1),(i,j),(i-1,j-1),(i+1,j)))        # columns

A = np.array([[sum((1 if k<2 else -1) for k,q in enumerate(r) if q==p)
               for p in interior] for r in rh], dtype=np.int64)
idx = np.array([[10*i+j for i,j in r] for r in rh]).T
bits = [sum((int(x)%2)<<j for j,x in enumerate(row)) for row in A]

def rank2(ids):
    basis = {}
    for i in ids:
        v = bits[i]
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)

def groups(N):
    g = {}
    sh = [1]
    def walk(k,prev,mask,nd,w):
        if nd > 8 or nd+N-k < 8:
            return
        if k == N:
            key = (tuple(sh),mask)
            if key not in g:
                g[key] = [w]
            elif g[key] is not None:
                if len(g[key]) == 3:
                    g[key] = None
                else:
                    g[key].append(w)
            return
        h = len(sh)
        for j in range(min(9,h+1)):
            if 0 < j < h and sh[j]==sh[j-1]:
                continue
            if j == h:
                sh.append(0)
            sh[j] += 1
            down = j>prev
            walk(k+1,j,mask | (int(down)<<(k-1)),nd+down,(w<<4)|(j+1))
            sh[j] -= 1
            if j == h:
                sh.pop()
    walk(1,0,0,0,1)
    return g

def ribbon(mask,N):
    cuts = [0]+[j for j in range(1,N) if mask & (1<<(j-1))]+[N]
    a = tuple(y-x for x,y in zip(cuts,cuts[1:]))
    lam = [0]*R
    for i in reversed(range(R-1)):
        lam[i] = lam[i+1]+a[i+1]-1
    return a,tuple(lam),tuple(x+y for x,y in zip(a,lam))

def active(a,lam,mu,words):
    cnt = np.zeros((10,10),dtype=np.int64)
    for w in words:
        for i in range(9,0,-1):
            for _ in range(a[i-1]):
                cnt[i,w&15] += 1
                w >>= 4
        assert w == 0
    H = cnt.cumsum(0).cumsum(1) + 3*np.cumsum((0,)+lam)[:,None]
    assert tuple(cnt.sum(0)[1:len(mu)+1]) == tuple(3*x for x in mu)
    p,q,r,s = H.ravel()[idx]
    slack = p+q-r-s
    assert np.min(slack)>=0
    return slack==0

def integer_weights(x,B):
    for scale in (1,2,6,60,2520,360360):
        if np.max(x)*scale > 10**12:
            break
        v = np.rint(scale*x).astype(np.int64)
        if min(v)>0 and not np.any(v@B):
            return v
    f = [Fraction(float(t)).limit_denominator(100000) for t in x]
    scale = lcm(*(v.denominator for v in f))
    v = [int(y*scale) for y in f]
    if min(v)>0 and all(sum(k*int(t) for k,t in zip(v,col))==0 for col in B.T):
        return v
    return None

cache = {}
def bound(tight):
    key = np.packbits(tight).tobytes()
    if key in cache:
        return cache[key]
    ids = np.flatnonzero(tight)
    B = A[ids]
    # If positive weights annihilate these inward normals, no feasible
    # displacement can open any of the tight inequalities.
    lp = linprog(np.ones(len(ids)), A_eq=B.T, b_eq=np.zeros(D),
                 bounds=(1,None), method="highs")
    if lp.success and integer_weights(lp.x,B) is not None:
        d = D-rank2(ids)
        if d>2:
            from sympy.polys.matrices import DomainMatrix
            from sympy import ZZ
            mat = DomainMatrix.from_list(B.tolist(),ZZ)
            d = D-mat.rank()
        result = ("certified",d)
    else:
        result = ("inspect",int(lp.status))
    cache[key] = result
    return result

t0 = monotonic()
total = Counter()
examples = Counter()
for N in range(11,16):
    g = groups(N)
    hist = Counter()
    nthree = sum(ws is not None and len(ws)==3 for ws in g.values())
    for (mu,mask),ws in g.items():
        if ws is None or len(ws)!=3:
            continue
        a,lam,nu = ribbon(mask,N)
        res = bound(active(a,lam,mu,ws))
        hist[res] += 1
        if examples[res]<1 or ((res[0]!="certified" or res[1]>2) and examples[res]<5):
            words = [format(w,'x') for w in ws]
            print("example",res,"a,lambda,mu,nu",a,lam,mu,nu,
                  "base reverse-row words",words,flush=True)
            examples[res] += 1
        if monotonic()-t0 > 265:
            break
    total.update(hist)
    print("area",N,"certificates",sorted(hist.items()),"tested",sum(hist.values()),
          "of",nthree,"distinct active sets so far",len(cache),
          "elapsed",round(monotonic()-t0,1),flush=True)
    del g
    if sum(hist.values())<nthree:
        break
print("total",sorted(total.items()))
```
