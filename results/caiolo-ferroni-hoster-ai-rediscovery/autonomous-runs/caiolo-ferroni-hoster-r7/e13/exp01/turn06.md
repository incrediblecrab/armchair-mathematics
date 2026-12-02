```python
from functools import cache
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

# Certify the remaining feasible ranks using independent field-size variables.
probes = {
    11: [(9,4096),(23,512),(1,4),(23,16)],
    12: [(17,16384),(7,256),(5,32),(11,16)],
    13: [(1,512),(1,32),(1,8),(1,2),(3,1)],
    14: [(1,1024),(1,64),(3,32),(1,4),(5,4)],
    15: [(1,1024),(3,256),(1,16),(3,16),(3,4),(4,1)],
    16: [(1,2048),(1,128),(3,64),(1,8),(3,8),(3,2)],
}

@cache
def gaussian(a,b,q):
    if b == 0 or a == b:
        return 1
    return gaussian(a-1,b-1,q) + q**b*gaussian(a-1,b,q)

@cache
def spanning(a,j,q):
    n = (q**a-1)//(q-1)
    if j<a or j>n:
        return 0
    return comb(n,j)-sum(gaussian(a,h,q)*spanning(h,j,q) for h in range(a))

@cache
def factor(gap,aug):
    d = gap-1+aug
    return tuple((-1)**(gap+1+i)*comb(d-i,i) for i in range(d//2+1))

def finish(rows,r,aug):
    out = [0]*((r-1+aug)//2+1)
    for j in range(r):
        for h,w in enumerate(factor(r-j,aug)):
            for i,c in enumerate(rows[j]):
                if w == 1:
                    out[i+h] = out[i+h]+c
                elif w == -1:
                    out[i+h] = out[i+h]-c
                else:
                    out[i+h] = out[i+h]+w*c
    return tuple(out)

@cache
def boolean(j):
    if j == 0:
        return (1,)
    return finish([[comb(j,l)*c for c in boolean(l)] for l in range(j)],j,1)

def newton(z):
    out = z.copy()
    d = z[3:]
    for i in range(3,len(z)):
        out[i] = d[0]
        d = d[1:]-d[:-1]
    return out

def certify(k):
    L = 12+k
    nodes = range(2,5+5*(L-1)+2)
    N = len(nodes)
    def vector(f):
        return np.array([f(z) for z in nodes],dtype=object)
    pts = [vector(lambda z:(z**u-1)//(z-1)) for u in range(7)]

    @cache
    def gv(u,h):
        return vector(lambda z:gaussian(u,h,z))

    @cache
    def exact(u,j,e):
        h = j-e
        if not 0<=h<=u:
            return None
        a = vector(lambda z:gaussian(u,h,z)*spanning(h,j,z))
        return a if np.any(a) else None

    @cache
    def atmost(u,j,e):
        vs = [v for i in range(e+1) if (v:=exact(u,j,i)) is not None]
        return sum(vs) if vs else None

    def low(u,v,j):
        C = np.zeros((N,N),dtype=object)
        for l in range(j+1):
            for e in range(min(l,k-1)+1):
                left = exact(u,l,e)
                right = atmost(v,j-l,k-1-e)
                if left is not None and right is not None:
                    C += left[:,None]*right[None,:]
        return C

    sat = {}
    counts,nonzero,miss = Counter(),Counter(),Counter()
    first = {}
    for u,v in sorted(((u,v) for u in range(7) for v in range(u+1)),key=sum):
        rank = u+v+k
        size = pts[u][:,None]+pts[v][None,:]
        eligible = size>=rank
        needF = rank<L and eligible.any()
        needH = v>=2 and rank>=11
        if not (needF or needH):
            continue
        rows = []
        for j in range(rank):
            C = low(u,v,j)
            rows.append([C*c for c in boolean(j)])
        for i in range(u+1):
            for h in range(v+1):
                if i==u and h==v:
                    continue
                F = sat.get((max(i,h),min(i,h)))
                if F is None:
                    continue
                j = i+h+k
                w = gv(u,i)[:,None]*gv(v,h)[None,:]
                for b,c in enumerate(F):
                    rows[j][b] += w*(c if i>=h else c.T)
        if needF:
            sat[u,v] = tuple(c*eligible for c in finish(rows,rank,1))
        if not needH:
            continue
        for R in range(11,rank+1):
            assert (size>=R).all()
            m = (R-1)//2
            g = finish(rows,R,0)
            Dq,Dp = (u-1)*(R-1),(v-1)*(R-1)
            raw = np.stack([c[:Dq+5,:Dp+5] for c in g],axis=2)
            co = newton(newton(raw).swapaxes(0,1)).swapaxes(0,1)
            assert not np.any(co[-1]) and not np.any(co[:,-1]), (u,v,k,R,"degree")
            co = co[:-1,:-1]
            mult = 1 if u==v else 2
            counts[R] += mult
            nonzero[R] += mult*int(np.sum(np.any(co!=0,axis=2)))
            vals = [co[:,:,0],co[:,:,m]]
            for j,(n,d) in enumerate(probes[R],1):
                vals.append(sum((-1)**(i+j)*n**i*d**(m-i)*co[:,:,i] for i in range(m+1)))
            for z,val in enumerate(vals):
                bad = val<0
                bad[:4,:4] |= val[:4,:4]<=0
                if np.any(bad):
                    miss[R,z] += mult*int(np.sum(bad))
                    qi,pi = np.argwhere(bad)[0]
                    first.setdefault((R,z),(u,v,k,int(qi),int(pi),tuple(co[qi,pi])))
    return counts,nonzero,miss,first

start = monotonic()
tot,nz,bad = Counter(),Counter(),Counter()
for k in range(1,5):
    ct,nt,bt,first = certify(k)
    tot.update(ct)
    nz.update(nt)
    bad.update(bt)
    print("k, ranks/triples, nonzero coefficient polynomials, sign failures, elapsed:",
          k,sorted(ct.items()),sorted(nt.items()),sorted(bt.items()),round(monotonic()-start,1),
          flush=True)
    if first:
        print("first failures:",first,flush=True)
print("totals by rank (ordered dimensions):",sorted(tot.items()),sorted(nz.items()),sorted(bad.items()))
```
