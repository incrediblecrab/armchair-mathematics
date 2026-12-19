```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
from functools import reduce, lru_cache
from operator import and_, or_
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def code(g,S):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(comb(S,2)))

def graph(n,E):
    g=[0]*n
    for v,w in E:
        g[v]|=1<<w
        g[w]|=1<<v
    return tuple(g)

P=set()
B4=[set() for _ in range(64)]
B5=[set() for _ in range(1024)]
for p in permutations(range(6)):
    if p[0]<p[-1]:
        g=graph(6,zip(p,p[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:
            B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360

@lru_cache(None)
def planes(n):
    k=1<<n
    f=(1<<k)-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def groups(contact,S,univ):
    b=[univ]
    for v in S:
        a=contact[v]
        b=[z&~a for z in b]+[z&a for z in b]
    return b

def model(g,req):
    n=len(g)
    f=(1<<(1<<n))-1
    p=planes(n)
    ok=p[0]|p[1]|p[2]|p[3]
    for S in comb(range(n),5):
        d=B5[code(g,S)]
        if d:
            z=groups(p,S,f)
            for i in d:
                ok &= ~z[i]
    masks=list(bits(ok))
    out=((1<<len(masks))-1)<<n
    full=out|((1<<n)-1)
    con=[sum(1<<(n+j) for j,m in enumerate(masks) if m>>v&1) for v in range(n)]
    nb=[g[v]|(1<<v)|con[v] for v in range(n)]+[m|out for m in masks]
    for S in comb(range(n),4):
        d=B4[code(g,S)]
        if d:
            z=groups(con,S,out)
            cut=[0]*16
            for i,j in d:
                cut[i]|=z[j]
            for i,b in enumerate(cut):
                if b:
                    for j in bits(z[i]):
                        nb[j]&=~b
    for j in range(n,len(nb)):
        nb[j]|=1<<j
    cop=list(cwr(range(n),3))
    ix={C:i for i,C in enumerate(cop)}
    mv=[tuple(bits(g[v]|(1<<v))) for v in range(n)]
    ds=[sorted({ix[tuple(sorted(d))] for d in product(*(mv[v] for v in C))}) for C in cop]
    T=[full&~(nb[a]|nb[b]|nb[c]) for a,b,c in cop]
    needs=[(ix[C],r) for C,r in sorted(req)]
    for t in range(1000):
        if any(not (T[j]>>r&1) for j,r in needs) or 0 in T:
            return ("lose",t)
        cache={}
        for b in set(T):
            z=0
            for v in bits(b):
                z|=nb[v]
                if z==full: break
            cache[b]=z
        D=[cache[b] for b in T]
        U=[reduce(and_,map(D.__getitem__,a),b) for b,a in zip(T,ds)]
        if U==T: break
        T=U
    else: raise AssertionError
    seen=[0]*len(cop)
    for i,r in needs: seen[i]|=1<<r
    best=None
    for j,b,src in (
        [(j,nb[r]&T[j],(cop[i],r)) for i,r in needs for j in ds[i]]
        +[(j,b,None) for j,b in enumerate(T)]
    ):
        if b&seen[j]: continue
        key=(b.bit_count(),(b&((1<<n)-1)).bit_count(),src is None,j)
        if best is None or key<best[0]: best=(key,src,cop[j],b)
    if best is None:
        return ("closed",)
    _,src,C,b=best
    return ("branch",src,C,tuple(v if v<n else ~masks[v-n] for v in bits(b)))

def add(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

def roots():
    R={}
    for s in (1,2):
        A,B=tuple(range(s)),tuple(range(s,4))
        h=list(comb(A,2))+list(comb(B,2))
        t=list(comb(range(1,4),2))
        perms=[p for p in permutations(range(4)) if p[0]==0 and set(p[:s])==set(A)]
        for H,T in product(range(1<<len(h)),range(8)):
            e=[h[j] for j in bits(H)]
            u=[t[j] for j in bits(T)]
            def im(E,p,L):
                return sum(1<<L.index(tuple(sorted((p[i],p[j])))) for i,j in E)
            if (H,T)!=min((im(e,p,h),im(u,p,t)) for p in perms): continue
            g=graph(8,list(product(A,B))+e+[(i,4+i) for i in range(4)]
                    +[(4,j) for j in (5,6,7)]+[(4+i,4+j) for i,j in u])
            if not any(code(g,S) in P for S in comb(range(8),6)):
                R.setdefault(g,[]).append((s,H,T))
    return R

req=frozenset((tuple(j for j in range(4) if j!=i),4+i) for i in range(4))
level=[]
start=time.monotonic()
for g,labels in roots().items():
    ans=model(g,req)
    assert ans[0]=="branch"
    _,src,C,R=ans
    rows=[]
    for v in R:
        G=g if v>=0 else add(g,~v)
        Q=req|{(C,v if v>=0 else len(g))}
        ans1=model(G,Q)
        if ans1[0]=="branch":
            level.append((labels[0],v,G,Q,ans1))
            rows.append((v,len(ans1[3])))
        else:
            rows.append((v,ans1))
    print("roots",labels,"replies: (old index or bitwise-complement mask, next width or status)",rows,flush=True)
print("live after first obligation",len(level),"elapsed",round(time.monotonic()-start,1),flush=True)
for label,v,g,Q,(_,src,C,R) in sorted(level,key=lambda a:len(a[-1][3])):
    if time.monotonic()-start>235:
        print("budget; unvisited obligations unresolved")
        break
    res=Counter()
    for w in R:
        G=g if w>=0 else add(g,~w)
        RR=Q|{(C,w if w>=0 else len(g))}
        a=model(G,RR)
        res[(a[0],len(a[3]) if a[0]=="branch" else a[1:])]+=1
    print("layer2",label,v,"from",src,"to",C,"results",dict(res),flush=True)
```
