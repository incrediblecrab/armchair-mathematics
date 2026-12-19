```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict
from math import gcd, prod
import time

# Certify or refute formal equality in the eight non-full sign blocks.
# All elimination below is over the integers, with content removal.
rho = (0, 0, 1, 2, 1)
G = ((0,1,2,3,4), (1,0,2,3,4), (0,1,4,3,2), (1,0,4,3,2))
cases = [
    ((14,1,1), 1,51,45), ((14,1,1),-1,54,45),
    ((12,2,2),-1,68,67),
    ((13,2,1), 1,122,118), ((13,2,1),-1,115,107),
    ((12,3,1), 1,190,189), ((12,3,1),-1,178,174),
    ((11,4,1),-1,215,214),
]

@lru_cache(None)
def comp(n,r):
    return ((n,),) if r==1 else tuple((i,)+u for i in range(n+1) for u in comp(n-i,r-1))
def perm(b,g): return tuple(b[i] for i in g)
@lru_cache(None)
def reps(k):
    bs = [tuple(x+3*y for x,y in zip(rho,u)) for u in comp(4-k,5)]
    return [b for b in bs if b==min(perm(b,g) for g in G)]

cols = [v for h in (3,2,1) for v in combinations(range(6),h)]
cid = {v:i for i,v in enumerate(cols)}
ok = [[all(x<=y for x,y in zip(a,b)) for b in cols] for a in cols]
@lru_cache(None)
def tabs(lam,b):
    if not b: return ((),) if lam==(0,0,0) else ()
    a,h,c=lam
    n=b[-1]
    out=[]
    for i in range(min(n,a-h)+1):
        for j in range(min(n-i,h-c)+1):
            z=n-i-j
            if z>c: continue
            mu=(a-i,h-j,c-z)
            for t in tabs(mu,b[:-1]):
                v=list(t)+[-1]*i
                for r in range(3):
                    for y in range(mu[r],lam[r]):
                        v[y]=cid[(() if v[y]<0 else cols[v[y]])+(len(b)-1,)]
                out.append(tuple(v))
    return tuple(out)
def sgn(v):
    return (-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
@lru_cache(None)
def terms(a): return [(p,sgn(p)) for p in permutations(cols[a])]
@lru_cache(None)
def product(a,b):
    f=defaultdict(int)
    for x,s in terms(a):
        for y,t in terms(b):
            m=tuple(tuple(sorted((u,y[i]))) if i<len(y) else (u,) for i,u in enumerate(x))
            f[m]+=s*t
    return {m:s for m,s in f.items() if s}
@lru_cache(None)
def pair(a,b):
    f=product(a,b).copy()
    out=[]
    while f:
        m=min(f)
        s=f[m]
        x=cid[tuple(row[0] for row in m)]
        y=cid[tuple(row[1] for row in m if len(row)>1)]
        assert ok[x][y] and x<a
        out.append((x,y,s))
        for key,w in product(x,y).items():
            f[key]=f.get(key,0)-s*w
            if not f[key]: del f[key]
    return out
@lru_cache(maxsize=90000)
def straight(t):
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if not ok[a][b]:
            v=defaultdict(int)
            for x,y,s in pair(a,b):
                u=tuple(sorted(t[:i]+(x,y)+t[i+2:]))
                for key,w in straight(u): v[key]+=s*w
            return tuple((key,w) for key,w in v.items() if w)
    return ((t,1),)
@lru_cache(None)
def relabel(mp):
    out=[]
    for a in cols:
        v=tuple(mp[i] for i in a)
        out.append((cid[tuple(sorted(v))],sgn(v)) if len(set(v))==len(v) else (-1,0))
    return out
@lru_cache(None)
def plan(k,b):
    out=[]
    for j in range(5):
        h=tuple(x+3*k*(i==j) for i,x in enumerate(b))
        a=min(perm(h,g) for g in G)
        for ig,g in enumerate(G):
            if perm(h,g)==a:
                out.append((a,relabel(g+(g[j],)),ig,tuple(b[j]+3*v for v in range(1,k))))
    return out
def marked(lam,sign):
    target=[(b,t) for b in reps(0) for t in tabs(lam,b)]
    idx={key:i for i,key in enumerate(target)}
    rows=[defaultdict(int) for _ in target]
    labels=[]
    src=0
    for k in range(1,5):
        for b in reps(k):
            for t in tabs(lam,b+(3*k,)):
                ids={}
                for a,mp,ig,den in plan(k,b):
                    w=(-1 if ig&1 else 1)*(sign if ig&2 else 1)
                    u=[]
                    for x in t:
                        y,e=mp[x]
                        if not e: break
                        w*=e
                        u.append(y)
                    else:
                        if den not in ids:
                            ids[den]=len(labels)
                            labels.append((src,den))
                        col=ids[den]
                        for key,v in straight(tuple(sorted(u))):
                            rows[idx[a,key]][col]+=w*v
                src+=1
        if k==1: cut=len(labels)
    return rows,labels,cut

def primitive(v):
    if v:
        h=gcd(*v.values())
        if h>1: return {j:x//h for j,x in v.items()}
    return v
def echelon(rows):
    base={}
    for raw in rows:
        v=primitive({j:x for j,x in raw.items() if x})
        while v:
            j=min(v)
            b=base.get(j)
            if b is None:
                base[j]=v
                break
            a,c=b[j],v[j]
            g=gcd(a,c)
            a,c=a//g,c//g
            if a!=1: v={i:a*x for i,x in v.items()}
            for i,x in b.items():
                z=v.get(i,0)-c*x
                if z: v[i]=z
                elif i in v: del v[i]
            v=primitive(v)
    return base

def certify(lam,sign,d,rmod):
    rows,labels,cut=marked(lam,sign)
    # Normalize content b by F(b)=prod_{j,h<u_j}(1+q*(rho_j+3h)).
    # F(b)/F(b+3k e_j) cancels the original numerator and leaves
    # precisely the reciprocal factors in den. The order-three part is constant.
    base=echelon(rows)
    r1=sum(i<cut for i in base)
    rest=[v for i,v in base.items() if i>=cut]
    live=sorted({i for v in rest for i in v})
    common=defaultdict(set)
    for i in live:
        src,den=labels[i]
        common[src].update(den)
    fac={i:tuple(sorted(common[labels[i][0]].difference(labels[i][1]))) for i in live}
    degrees=defaultdict(int)
    for i in live:
        s=labels[i][0]
        degrees[s]=max(degrees[s],len(fac[i]))
    def rank_at(q):
        weights={f:prod(1+q*t for t in f) for f in set(fac.values())}
        def evaluated():
            for v in rest:
                row=defaultdict(int)
                for i,x in v.items(): row[labels[i][0]]+=x*weights[fac[i]]
                yield row
        return len(echelon(evaluated()))
    r2=rank_at(0)
    assert r1+r2==rmod,(lam,sign,r1,r2,rmod)
    h=r2+1
    if h>min(len(rest),len(degrees)):
        return r1,r2,len(rest),len(degrees),0,"size bound"
    D=sum(sorted(degrees.values(),reverse=True)[:h])
    # Each h-minor has integer coefficients and degree <=D; q=0 already checked.
    for q in range(1,D+1):
        rq=rank_at(q)
        if rq>r2: return r1,r2,len(rest),len(degrees),q,("GAIN",r1+rq)
    return r1,r2,len(rest),len(degrees),D+1,"polynomial identity"

start=time.monotonic()
print("shape, sign, target, classical; order3 rank, residual rank, residual shape, "
      "number of exact evaluations, certificate",flush=True)
for lam,s,d,r in cases:
    ans=certify(lam,s,d,r)
    print(lam,s,d,r,ans,round(time.monotonic()-start,1),flush=True)
```
