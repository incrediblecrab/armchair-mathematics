```python
from itertools import combinations, accumulate
from math import prod, comb
from collections import Counter
import numpy as np

P = 53
assert P > 2 * 24

def patterns():
    for w in range(5, 25):
        for inner in combinations(range(1, w), 4):
            s = (0,) + inner + (w,)
            g = tuple(y-x for x,y in zip(s,s[1:]))
            if g <= g[::-1] and sum(d % 2 == 0 for d in g) <= 1:
                yield w,s,g

def triples(s):
    h = [(-1)**x * prod(x-y for y in s if y != x) for x in s]
    return [(a,b,c,(c-b)*u,(a-c)*v,(b-a)*t)
            for a,b,c,u,v,t in zip(s,s[1:],s[2:],h,h[1:],h[2:])]

def exact(E,w,A,B):
    out = []
    for a,b,c,u,v,t in E:
        U = prod(range(A+a+1,A+b+1))
        T = prod(range(A+b+1,A+c+1))
        V = prod(range(B+w-b+1,B+w-a+1))
        Z = prod(range(B+w-c+1,B+w-b+1))
        out.append(u*U*T + v*V*T + t*V*Z)
    return out

def rref(rows,p):
    rows = [[x % p for x in row] for row in rows]
    r = 0
    for j in (0,1):
        i = next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[r],rows[i] = rows[i],rows[r]
        t = pow(rows[r][j],-1,p)
        rows[r] = [x*t % p for x in rows[r]]
        for k in range(len(rows)):
            if k != r:
                t = rows[k][j]
                rows[k] = [(x-t*y)%p for x,y in zip(rows[k],rows[r])]
        r += 1
    return r, not any(x==y==0 and z for x,y,z in rows), rows

def run(p):
    # All products (z+i+1)...(z+j) for z in F_p, without division.
    z = np.arange(p,dtype=np.int64)
    T = {}
    for i in range(25):
        f = np.ones(p,dtype=np.int64)
        T[i,i] = f
        for j in range(i+1,25):
            f = f*(z+j)%p
            T[i,j] = f
    stats, by_width, remaining, hits = Counter(), Counter(), [], set()
    for w,s,g in patterns():
        stats["patterns"] += 1
        by_width[w] += 1
        E = triples(s)
        aa = bb = None
        for a,b,c,u,v,t in E:
            # At fixed A, the retained B's are precisely the linear factors
            # of gcd(B^p-B, E_0(A,B), ..., E_i(A,B)) over F_p.
            f,j = T[a,c],T[b,c]
            k,l = T[w-b,w-a],T[w-c,w-a]
            if aa is None:
                mat = ((u%p)*f[:,None] + (v%p)*j[:,None]*k[None,:] + (t%p)*l[None,:])%p
                aa,bb = np.nonzero(mat==0)
            else:
                ok = ((u%p)*f[aa] + (v%p)*j[aa]*k[bb] + (t%p)*l[bb])%p == 0
                aa,bb = aa[ok],bb[ok]
            if not len(aa):
                break
        if not len(aa):
            stats["no mod-p root"] += 1
            continue
        pending = []
        for A,B in zip(aa.tolist(),bb.tolist()):
            A = A if 2*A<p else A-p
            B = B if 2*B<p else B-p
            e = exact(E,w,A,B)
            assert all(x%p==0 for x in e)
            da,db = exact(E,w,A+p,B),exact(E,w,A,B+p)
            rank,ok,_ = rref([((x-y)//p,(z-y)//p,-y//p) for x,z,y in zip(da,db,e)],p)
            if not ok:
                stats["roots obstructed mod p^2"] += 1
            elif rank==2 and not any(e):
                # Full column rank gives at most one lift at EVERY power;
                # this exact integer pair is consequently the only one.
                stats["unique exact lifts"] += 1
                if min(A,B)>=0:
                    n=A+B+w
                    K=tuple(A+x for x in s)
                    M=tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in K) for j in range(4))
                    assert M==(0,0,0,0)
                    hits.add((n,K,M))
            else:
                stats["root pending rank "+str(rank)] += 1
                pending.append((A,B,rank,not any(e)))
        if pending:
            remaining.append((w,g,pending))
    print("prime",p,"statistics",dict(stats))
    print("patterns by span",sorted(by_width.items()))
    print("all directly certified admissible hits",sorted(hits))
    print("patterns still requiring elimination",len(remaining))
    print("examples of pending residue classes",remaining[:18])

run(P)
```
