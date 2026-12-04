```python
from collections import Counter
from functools import lru_cache
from math import factorial
from time import monotonic

# Independent completeness audit. Count disks with an ordered boundary,
# so a disk with b boundary vertices contributes 2*b / |Aut(disk)|.
# Counts of markings on these rooted disks do not require Burnside.
@lru_cache(None)
def disks(b,i):
    if b == 2:
        return int(i == 0)  # a bare edge
    split = sum(disks(q,j)*disks(b+1-q,i-j)
                for q in range(2,b) for j in range(i+1))
    if i == 0:
        return split
    # If the third corner of the root triangle is interior, erase the
    # root edge. The resulting (b+1)-gon must not contain that edge as
    # a chord; disks with the forbidden chord split into a 3- and b-gon.
    return (split + disks(b+1,i-1)
            - sum(disks(3,j)*disks(b,i-1-j) for j in range(i)))

def closed(b,i):
    a = 2*factorial(2*b-3)*factorial(4*i+2*b-5)
    d = factorial(b-1)*factorial(b-3)*factorial(i)*factorial(3*i+2*b-3)
    assert a%d == 0
    return a//d

def rotation(F):
    s=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b],s[b][c],s[c][a]=c,a,b
    R=[]
    for t in s:
        w=next(iter(t))
        q=[w]
        while t[q[-1]]!=w:
            q.append(t[q[-1]])
        assert len(q)==len(t)
        R.append(q)
    return R

def canonical(R,aut=False):
    D=list(map(len,R))
    cnt=Counter(D)
    d=min(cnt,key=lambda k:(cnt[k],k))
    flags=[(D[w],D[q[(j+h)%d]],v,j,h)
           for v,q in enumerate(R) if len(q)==d for j,w in enumerate(q) for h in (-1,1)]
    pre=min(flags)[:2]
    best=None
    labs=[]
    for db,dc,v,j,h in flags:
        if (db,dc)!=pre: continue
        order,par,ids=[v],[R[v][j]],{v:0}
        code=bytearray()
        for i,a in enumerate(order):
            q=R[a]
            s=q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                b=q[(s+h*z)%len(q)]
                if b not in ids:
                    ids[b]=len(order)
                    order.append(b)
                    par.append(a)
                code.append(ids[b])
        if best is None or code<best:
            best=code
            if aut: labs=[order]
        elif aut and code==best:
            labs.append(order)
    if not aut: return bytes(best)
    inv=[labs[0].index(i) for i in range(len(R))]
    return [tuple(o[i] for i in inv) for o in labs]

def grow(P):
    seen={}
    for F in P:
        R=rotation(F)
        n=len(R)
        for i,(a,b,c) in enumerate(F):
            T=F[:i]+F[i+1:]+((a,b,n),(b,c,n),(c,a,n))
            seen.setdefault(canonical(rotation(T)),T)
        for v,q in enumerate(R):
            d=len(q)
            for s in range(3,min(4,d)+1):
                if d+2-s<s: continue
                for j in range(d):
                    p=(q+q)[j:j+s]
                    if d+2-s==s and p[0]>p[-1]: continue
                    rm={frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T=tuple(f for f in F if frozenset(f) not in rm)
                    T+=tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(canonical(rotation(T)),T)
    return list(seen.values())

start=monotonic()
P=[((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
cumulative=Counter()
expected=[0,0,2,9,43,238,1449,9613,67120,488169]
for n in range(3,15):  # disk order
    pred={b:disks(b,n-b) for b in range(3,n+1)}
    assert all(v==closed(b,n-b) for b,v in pred.items())
    flags=sum(pred[b] for b in range(4,n))
    marks=sum(pred[b] << (2*n-2-b) for b in range(4,n))
    cumulative["rooted cores"]+=flags
    cumulative["rooted marks"]+=marks
    if n<=12:
        if n>3: P=grow(P)
        mass=Counter()
        unrooted=Counter()
        for F in P:
            R=rotation(F)
            G=canonical(R,True)
            used=set()
            for a,q in enumerate(R):
                if a in used: continue
                orbit={g[a] for g in G}
                used.update(orbit)
                stabilizer=len(G)//len(orbit)
                b=len(q)
                assert 2*b%stabilizer==0
                mass[b]+=2*b//stabilizer
                unrooted[b]+=1
        assert dict(mass)==pred,(n,mass,pred)
        cnt=sum(unrooted[b] for b in range(4,n))
        assert cnt==expected[n-3]
        audit=f"matches generated rooted mass in every perimeter; unrooted target cores {cnt}"
    else:
        audit="covered by composition: capped sphere has at most 15 vertices"
    print("disk order",n,"boundary-ordered target cores",flags,"boundary-ordered markings",marks,
          audit,"elapsed",round(monotonic()-start,1),flush=True)
print("totals through disk order 14:",dict(cumulative))
edge=[1,1,2,4,13,41,162,698,3328,16776,88384]
patch=[1,1,1,3,13,47,217,1041,5288,27844,150608]
print("inequivalent irreducible templates through sphere order 15:",
      sum(edge),"deletion templates,",sum(patch),"triangular patch templates")
```
