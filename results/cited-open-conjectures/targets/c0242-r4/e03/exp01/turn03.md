```python
from itertools import accumulate
from math import prod, comb
from collections import Counter
from time import monotonic
import numpy as np

def patterns(w):
    for even in ([-1] if w % 2 else range(5)):
        base = tuple(1 + (i == even) for i in range(5))
        m = (w - sum(base)) // 2
        for a in range(m + 1):
            for b in range(m - a + 1):
                for c in range(m - a - b + 1):
                    for d in range(m - a - b - c + 1):
                        z = (a,b,c,d,m-a-b-c-d)
                        g = tuple(k+2*j for k,j in zip(base,z))
                        if g <= g[::-1]:
                            yield g

def equations(g):
    s = (0,*accumulate(g))
    h = [(-1)**x * prod(x-y for y in s if y != x) for x in s]
    return s, [(a,b,c,(c-b)*u,(a-c)*v,(b-a)*t)
               for a,b,c,u,v,t in zip(s,s[1:],s[2:],h,h[1:],h[2:])]

def exact(s,E,A,B):
    w = s[-1]
    U = [prod(range(A+a+1,A+b+1)) for a,b in zip(s,s[1:])]
    V = [prod(range(B+w-b+1,B+w-a+1)) for a,b in zip(s,s[1:])]
    return [u*U[i]*U[i+1]+v*V[i]*U[i+1]+t*V[i]*V[i+1]
            for i,(_,_,_,u,v,t) in enumerate(E)]

def product_table(p,wmax):
    z = np.arange(p,dtype=np.int64)
    T = {}
    for i in range(wmax+1):
        f = np.ones(p,dtype=np.int64)
        T[i,i] = f
        for j in range(i+1,wmax+1):
            f = f*(z+j)%p
            T[i,j] = f
    return T

def lift_digit(J,r,p):
    # Return None for inconsistency, () for a nonunique next digit.
    rows = [[x%p,y%p,z%p] for (x,y),z in zip(J,r)]
    rank = 0
    for j in (0,1):
        i = next((i for i in range(rank,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[rank],rows[i] = rows[i],rows[rank]
        t = pow(rows[rank][j],-1,p)
        rows[rank] = [x*t%p for x in rows[rank]]
        for k in range(len(rows)):
            if k != rank:
                t = rows[k][j]
                rows[k] = [(x-t*y)%p for x,y in zip(rows[k],rows[rank])]
        rank += 1
    if any(x==y==0 and z for x,y,z in rows):
        return None
    return (rows[0][2],rows[1][2]) if rank==2 else ()

def centered(x,m):
    return (x+m//2)%m-m//2

def certificate(s,A,B,hits):
    if min(A,B)<0:
        return
    n = A+B+s[-1]
    K = tuple(A+x for x in s)
    M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in K) for j in range(4))
    assert M==(0,0,0,0)
    hits.add((n,K,M))

def filter_pattern(s,E,p,T,stats,hits):
    w = s[-1]
    aa = bb = None
    for a,b,c,u,v,t in E:
        f,j,k,l = T[a,c],T[b,c],T[w-b,w-a],T[w-c,w-a]
        if aa is None:
            aa,bb = np.nonzero(((u%p)*f[:,None]+(v%p)*j[:,None]*k+(t%p)*l)%p==0)
        else:
            keep = ((u%p)*f[aa]+(v%p)*j[aa]*k[bb]+(t%p)*l[bb])%p==0
            aa,bb = aa[keep],bb[keep]
        if not len(aa):
            stats["no common residue"] += 1
            return []
    pending = []
    for A,B in zip(aa.tolist(),bb.tolist()):
        A,B = centered(A,p),centered(B,p)
        e = exact(s,E,A,B)
        da,db = exact(s,E,A+p,B),exact(s,E,A,B+p)
        J = [((x-y)//p,(z-y)//p) for x,z,y in zip(da,db,e)]
        m = p
        for level in range(1,6):
            assert all(y%m==0 for y in e)
            d = lift_digit(J,[-y//m for y in e],p)
            if d is None:
                stats[f"obstructed at power {level+1}"] += 1
                break
            if not any(e):
                certificate(s,A,B,hits)
            if not d:
                stats["singular residue retained"] += 1
                pending.append((A,B,m,"singular"))
                break
            if not any(e):
                stats["unique lift identified exactly"] += 1
                break
            A,B = centered(A+m*d[0],m*p),centered(B+m*d[1],m*p)
            m *= p
            e = exact(s,E,A,B)
        else:
            stats["higher lift retained"] += 1
            pending.append((A,B,m,"regular"))
    return pending

t0 = monotonic()
p,q = 67,139
tables = {r:product_table(r,64) for r in (p,q)}
stats = {r:Counter() for r in (p,q)}
total = 0
unresolved = []
hits = set()
for w in range(5,65):
    count = 0
    for g in patterns(w):
        count += 1
        s,E = equations(g)
        r1 = filter_pattern(s,E,p,tables[p],stats[p],hits)
        if r1:
            r2 = filter_pattern(s,E,q,tables[q],stats[q],hits)
            if r2:
                unresolved.append((w,g,r1,r2))
    total += count
    if w in (24,32,40,48,56,64) or monotonic()-t0>235:
        print("through span",w,"patterns",total,"unresolved",len(unresolved),
              "elapsed",round(monotonic()-t0,1),flush=True)
    if monotonic()-t0>235:
        break
print("last complete span",w,"patterns",total)
print("sieve statistics",{r:dict(stats[r]) for r in (p,q)})
print("direct moment certificates",sorted(hits))
print("patterns requiring symbolic elimination",len(unresolved))
for row in unresolved[:80]:
    print(row)
```
