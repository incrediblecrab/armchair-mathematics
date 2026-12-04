```python
from functools import lru_cache
from itertools import permutations, product

# In a polygon side, successive seam edges can have different off-seam
# vertices opposite them. Between two such vertices is a fan about their
# common seam vertex. Compute hardest correlated interfaces for a fan
# of arbitrary positive length, including arbitrary polygon decorations
# on each edge opposite the hub.
def canonical(p):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in p)

tr=tuple(p for p in product(range(4),repeat=3) if canonical(p)==p)
ix={p:i for i,p in enumerate(tr)}
sat=tuple(15 if m.bit_count()>=3 else m for m in range(16))
ren={}
for p in product(range(4),repeat=3):
    key=canonical(p)
    g=next(g for g in permutations(range(4)) if tuple(g[a] for a in key)==p)
    ren[p]=ix[key],tuple(sum(1<<g[a] for a in range(4) if (m>>a)&1) for m in range(16))

def top(S):
    out=[]
    for x in sorted(set(S),key=int.bit_count,reverse=True):
        if not any((x|y)==y for y in out): out.append(x)
    return tuple(sorted(out))

@lru_cache(None)
def named(T,p):
    i,g=ren[p]
    return tuple(g[x&15]|(g[(x>>4)&15]<<4)|(g[x>>8]<<8) for x in T[i])

@lru_cache(None)
def harder(A,B):
    return all(all(any((x|y)==y for y in bb) for x in aa) for aa,bb in zip(A,B))

def unit(mark,ear):
    # The unmarked ear is the hardest nontrivial rooted polygon decoration
    # (turn 5); the naked edge must also be allowed.
    result=[]
    for a,b,c in tr:
        rows=[]
        if (not mark or len({a,b,c})==3) and (not ear or b!=c):
            tip=(1<<(6-a-b-c)) if mark else 0
            for d in range(4) if ear else [None]:
                e=0 if d is None else 1<<d
                A=sat[(1<<b)|(1<<c)|tip]
                B=sat[(1<<a)|(1<<c)|e|tip]
                C=sat[(1<<a)|(1<<b)|e|tip]
                rows.append(A|(B<<4)|(C<<8))
        result.append(top(rows))
    return tuple(result)

@lru_cache(None)
def extend(L,R):
    result=[]
    for a,b,c in tr:
        rows=[]
        for d in range(4):
            for x in named(L,(a,b,d)):
                for y in named(R,(a,d,c)):
                    # The forgotten rim vertex has neighbors in both
                    # pieces besides the hub, hence actual degree >=3.
                    if ((x>>8)|((y>>4)&15)).bit_count()>=3:
                        rows.append(sat[(x|y)&15]|(x&240)|(y&3840))
        result.append(top(rows))
    return tuple(result)

def prune(D):
    return {T:w for T,w in D.items() if not any(U!=T and harder(U,T) for U in D)}

for allowed in (False,True):
    units={unit(m,e):(m,e) for m in range(1+allowed) for e in range(2)}
    D=prune({u:(me,) for u,me in units.items()})
    for dep in range(2,31):
        C=dict(D)
        for L,w in D.items():
            for R,me in units.items():
                T=extend(L,R)
                C.setdefault(T,w+(me,))
        B=prune(C)
        print("hub marks allowed, depth, generated+old, minima",allowed,dep,len(C),len(B),flush=True)
        if B.keys()==D.keys():
            D=B
            break
        D=B
    else:
        raise RuntimeError("no closure at depth 30")
    assert all(any(harder(U,T) for U in D) for T in units)
    assert all(any(harder(U,extend(T,R)) for U in D) for T in D for R in units)
    print("verified seed/extension inclusions",len(units),len(units)*len(D),flush=True)
    for T,w in sorted(D.items(),key=lambda z:(len(z[1]),z[1])):
        print("word of (mark triangle, attach ear opposite hub):",w,
              "profile sizes",tuple(map(len,T)),flush=True)
```
