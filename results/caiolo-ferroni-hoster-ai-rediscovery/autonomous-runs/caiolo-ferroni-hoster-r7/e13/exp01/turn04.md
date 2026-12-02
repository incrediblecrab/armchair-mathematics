```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# Test all independent field sizes via tensor-product Newton coefficients.
# Sizes 2,3,4 are separate charts; sizes >=5 use differences based at 5.
L = 10
Dmax = 5*(L-1)
nodes = list(range(2, 5+Dmax+2))  # includes one extra degree-check node
N = len(nodes)
probes = {5:[(1,4)], 6:[(25,256)], 7:[(11,256),(19,32)],
          8:[(5,256),(1,4)], 9:[(9,2048),(17,128),(31,32)],
          10:[(9,2048),(19,256),(7,16)]}

@cache
def G(n,h,q):
    if h == 0 or h == n:
        return 1
    return G(n-1,h-1,q) + q**h*G(n-1,h,q)

@cache
def pts(u,q):
    return (q**u-1)//(q-1)

@cache
def span(u,j,q):
    if j < u or j > pts(u,q):
        return 0
    return comb(pts(u,q),j)-sum(G(u,h,q)*span(h,j,q) for h in range(u))

@cache
def gv(u,h):
    return np.array([G(u,h,q) for q in nodes],dtype=object)

@cache
def part(u,j,e):
    # j-sets of nullity exactly e in a fixed u-dimensional subspace.
    h = j-e
    if not 0 <= h <= u:
        return None
    vals = [G(u,h,q)*span(h,j,q) for q in nodes]
    return np.array(vals,dtype=object) if any(vals) else None

@cache
def part_le(u,j,e):
    z = [v for i in range(e+1) if (v:=part(u,j,i)) is not None]
    return sum(z) if z else None

def low_count(u,v,j,k):
    total = np.zeros((N,N),dtype=object)
    for l in range(j+1):
        for e in range(min(l,k-1)+1):
            left = part(u,l,e)
            right = part_le(v,j-l,k-1-e)
            if left is not None and right is not None:
                total += left[:,None]*right[None,:]
    return total

@cache
def kernel(gap,aug):
    # Gamma coefficients of (-1)^(gap+1) [gap+aug]_x.
    d = gap-1+aug
    return tuple((-1)**(gap+1+i)*comb(d-i,i) for i in range(d//2+1))

def finish(rows,r,aug):
    out = [0]*((r-1+aug)//2+1)
    for j in range(r):
        for b,w in enumerate(kernel(r-j,aug)):
            for a,c in enumerate(rows[j]):
                out[a+b] = out[a+b]+w*c
    return tuple(out)

@cache
def boolean(j):
    if not j:
        return (1,)
    return finish([[comb(j,l)*c for c in boolean(l)] for l in range(j)],j,1)

def newton(z):
    out = z.copy()
    d = z[3:]
    for i in range(3,len(z)):
        out[i] = d[0]
        d = d[1:]-d[:-1]
    return out

pairs = sorted(((u,v) for u in range(7) for v in range(7)),key=sum)
points = {u: np.array([pts(u,q) for q in nodes],dtype=object) for u in range(7)}
charts, nonzero, failures, anchors = Counter(), Counter(), Counter(), Counter()
first = {}
known = {(2,2,2,4,1,5):(22,333,190), (3,3,2,4,1,6):(28344,776067,1323146),
         (4,4,2,2,2,10):(3814336,2094758208,57702657901,240313820532,142826592472)}
for k in range(1,5):
    sat = {}
    for u,v in pairs:
        rank = u+v+k
        size = points[u][:,None]+points[v][None,:]
        eligible = size>=rank
        needF = rank<L and eligible.any()
        needH = min(u,v)>=2 and rank>=5
        if not (needF or needH):
            continue
        rows = []
        for j in range(min(rank,L)):
            count = low_count(u,v,j,k)
            rows.append([count*c for c in boolean(j)])
        for (i,h),F in sat.items():
            if i<=u and h<=v:
                j = i+h+k
                if j>=min(rank,L):
                    continue
                W = gv(u,i)[:,None]*gv(v,h)[None,:]
                for b,c in enumerate(F):
                    rows[j][b] += W*c
        if needF:
            sat[u,v] = tuple(c*eligible for c in finish(rows,rank,1))
        if not needH:
            continue
        for R in range(5,min(rank,L)+1):
            gam = finish(rows,R,0)
            for (a,b,q,p,kk,RR),expected in known.items():
                if (u,v,k,R)==(a,b,kk,RR):
                    assert tuple(c[q-2,p-2] for c in gam)==expected
            Dq,Dp = (u-1)*(R-1),(v-1)*(R-1)
            raw = np.stack(gam,axis=2)[:Dq+5,:Dp+5,:]
            co = newton(newton(raw).swapaxes(0,1)).swapaxes(0,1)
            assert not np.any(co[-1]) and not np.any(co[:,-1]), (u,v,k,R,"degree")
            co = co[:-1,:-1]
            feasible = np.ones(co.shape[:2],dtype=bool)
            feasible[:3,:3] = size[:3,:3]>=R
            active = np.any(co!=0,axis=2) & feasible
            strict = np.zeros_like(feasible)
            strict[:4,:4] = True
            strict &= feasible
            charts[R] += int(np.sum(strict))
            nonzero[R] += int(np.sum(active))
            m = co.shape[2]-1
            vals = [co[:,:,0],co[:,:,m]]
            for i,(n,d) in enumerate(probes[R],1):
                vals.append(sum(((-1)**i)*(-n)**j*d**(m-j)*co[:,:,j]
                                for j in range(m+1)))
            for index,val in enumerate(vals):
                bad = ((val<0)&active) | ((val<=0)&strict)
                if np.any(bad):
                    failures[R,index] += int(np.sum(bad))
                    qi,pi = np.argwhere(bad)[0]
                    first.setdefault((R,index),(u,v,k,int(qi),int(pi),
                                               tuple(co[qi,pi]),val[qi,pi]))
            anchors[R] += 1
    print("finished k =",k,"cumulative sign failures:",sorted(failures.items()),flush=True)
print("parameter triples (a,b,k) by rank:",sorted(anchors.items()))
print("feasible field charts by rank:",sorted(charts.items()))
print("nonzero tensor Newton coefficient polynomials by rank:",sorted(nonzero.items()))
print("failed signs (rank,index), counts:",sorted(failures.items()))
print("first failed coefficients:",first)
```
