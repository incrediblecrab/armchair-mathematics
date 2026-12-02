```python
from math import comb, factorial
from functools import cache
import time
import numpy as np
import sympy as sp

z = sp.Symbol("z")
R = 52
W = (factorial(R+1)*(R+2)**4).bit_length()+2
MASK = (1 << W)-1
B = 23
BASE = 1 << B

def advance(layer, pos):
    nxt = {}
    for key,(D,A) in layer.items():
        h = len(D)
        for e in range(3-len(key)):
            if pos == 1:
                nxt[(pos,)*e] = ((factorial(e+1),)+(0,)*e,(0,)*(e+1))
                continue
            tail, prefix = sum(D)+sum(A), 0
            nd, na = [], []
            for i in range(h+1):
                ways = (1 if e==0 else 2*(h+1-i) if e==1 else
                        3*(h+2-i)*(h+1-i))
                nd.append(tail*ways)
                na.append((prefix*ways)<<W)
                if i<h:
                    tail -= D[i]+A[i]
                    prefix += D[i]
            nxt[key+(pos,)*e] = (nd+[0]*e, na+[0]*e)
    return nxt

def sep(r):
    h = r-2
    A, F = [1], [1]+[0]*h
    for m in range(1,h+1):
        A = [(k+1)*(A[k] if k<len(A) else 0)+(m-k)*(A[k-1] if k else 0)
             for k in range(m)]
        for k,a in enumerate(A):
            F[k+1] += comb(h,m)*a
    G = []
    for k in range(h//2+1):
        G.append(F[k])
        for i in range(h-2*k+1):
            F[k+i] -= G[-1]*comb(h-2*k,i)
    assert not any(F)
    S = sp.Poly.from_list([a*(-1)**k for k,a in enumerate(G)][::-1],z)
    prec = 2*r+60
    den = 1<<prec
    roots = S.intervals(eps=sp.Rational(1,den))
    assert len(roots)==S.degree() and all(a>0 and mult==1 for (a,b),mult in roots)
    return [(int(sp.floor(a*den)),int(sp.ceiling(b*den)),prec)
            for (a,b),mult in roots[:(r-1)//2-1]]

@cache
def partcount(n,b):
    if n==0:
        return 1
    if n<0 or b<1:
        return 0
    return partcount(n,b-1)+partcount(n-b,b)

def stats(r):
    n = r+1
    types = sum(partcount(q,q)-2 for q in range(2,n+1))
    mixed = sum(partcount(q,q)-2-q//2 for q in range(3,n+1))
    return types,mixed,types*n,types*n*((r-1)//2-1)

def check(layer,r):
    s,n,d = r-1,r+1,(r-1)//2
    keys = [key for key in layer if len(key)==2]
    hidx = np.array([a-1 for a,b in keys])
    kidx = np.array([b-1 for a,b in keys])
    diag = hidx==kidx
    order = np.argsort(hidx[diag])
    P = []
    for key in keys:
        D,A = layer[key]
        tail,acc = sum(D)+sum(A),0
        row = []
        for v,w in zip(D,A):
            acc += tail
            row.append(acc)
            tail -= v+w
        assert tail==0 and len(row)==n and row[-1]>>((d+1)*W)==0
        assert row[0]&MASK and row[0]>>(d*W)
        P.append(row)
    e = [max(0,max(((row[-1]>>(i*W))&MASK).bit_length() for row in P)-2*B)
         for i in range(d+1)]
    slices = [(i*W+ei,MASK>>ei) for i,ei in enumerate(e)]
    roots = sep(r)
    J = len(roots)
    weights = []
    for j,(l,u,prec) in enumerate(roots,1):
        # Common denominator 2**(prec*d); signed lower bounds at the actual root.
        weights.append([((l**i if (i+j)%2==0 else -u**i)<<(prec*(d-i)))
                        for i in range(d+1)])
    wm = []
    for row in weights:
        w = [v<<ei for v,ei in zip(row,e)]
        f = max(0,max(abs(v).bit_length() for v in w)-2*B)
        wm.append([v>>f for v in w])
    wm = np.array(wm,dtype=np.int64).T.copy()
    wh,wl = wm>>B, wm&(BASE-1)
    correction = np.minimum(wm,0).sum(axis=0)>>(2*B)
    # Each entry of the following matrices and each double suffix sum fits int64.
    assert (s*(s+1)//2)*(d+2)*(BASE+1)**2 < 2**63
    assert (d+1)*2*(BASE+1)**2 < 2**63
    raw_noncert = coarse_tail = exact_tail = 0
    first = None
    hgrid,kgrid = np.triu_indices(s,1)
    for u in range(n):
        co = np.array([[(row[u]>>sh)&mask for sh,mask in slices] for row in P],
                      dtype=np.int64)
        ah,al = co>>B, co&(BASE-1)
        # Discarded low*low is nonnegative, even for signed weights (floor division).
        val = ah@wh + ((al@wh+ah@wl)>>B) + correction
        raw_noncert += int(np.count_nonzero(val<=0))
        triple = np.cumsum(val[diag][order][::-1],axis=0)[::-1]
        box = np.zeros((s,s,J),dtype=np.int64)
        box[hidx[~diag],kidx[~diag]] = val[~diag]
        box = np.cumsum(np.cumsum(box[::-1,::-1],axis=0),axis=1)[::-1,::-1]
        def full(t,a,b,j):
            packed = sum(row[u] for (h,k),row in zip(keys,P)
                         if (h==k if t=="triple" else h<k) and h>=a and k>=b)
            C = [(packed>>(i*W))&MASK for i in range(d+1)]
            assert packed>>((d+1)*W)==0
            return sum(c*w for c,w in zip(C,weights[j]))
        for a,j in np.argwhere(triple<=0):
            coarse_tail += 1
            if full("triple",int(a)+1,int(a)+1,int(j))<=0:
                exact_tail += 1
                if first is None:
                    first = ("triple",u,int(a)+1,int(j)+1)
        for ij,j in np.argwhere(box[hgrid,kgrid]<=0):
            coarse_tail += 1
            a,b = int(hgrid[ij])+1,int(kgrid[ij])+1
            if full("pair",a,b,int(j))<=0:
                exact_tail += 1
                if first is None:
                    first = ("pair",u,a,b,int(j)+1)
    print("r; types,mixed,prefixes,sign targets; raw uncertified, "
          "suffixes needing full precision, suffixes still uncertified, first:",
          r,stats(r),raw_noncert,coarse_tail,exact_tail,first,flush=True)
    return exact_tail

start = time.monotonic()
layer = {():((1,),(0,))}
last = 36
for s in range(1,R):
    layer = advance(layer,s)
    r = s+1
    if r==11 or r>=37:
        before = time.monotonic()
        fail = check(layer,r)
        if fail:
            break
        if r>=37:
            last = r
        dt = time.monotonic()-before
        if time.monotonic()-start+1.6*dt>245:
            break
print("cumulative 5..last: last, types, mixed, prefixes, implied type-signs:",
      last,*map(sum,zip(*(stats(r) for r in range(5,last+1)))),flush=True)
```
