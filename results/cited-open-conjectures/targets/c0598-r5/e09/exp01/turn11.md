```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import lru_cache, reduce
from operator import and_
from collections import Counter
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def graph(n,E):
    g=[0]*n
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)

def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)

def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))

P=set()
B5=[set() for _ in range(1024)]
B4=[set() for _ in range(64)]
for p in permutations(range(6)):
    if p[0]<p[-1]:
        g=graph(6,zip(p,p[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360

def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]
                 +[(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])

# Each no-good below was exhausted in an earlier turn. It is forbidden only
# when the four exterior vertices are winning for their respective vacancies.
excluded=[(1,0,0),(1,0,7),(1,1,6),(1,1,7),(1,3,4),(1,7,1),
          (2,0,0),(2,0,4),(2,2,1)]
def starcode(g,p,vs):
    return (code(g,p),code(g,vs))
badstar=set()
for label in excluded:
    g=seed(*label)
    for p in permutations(range(4)):
        badstar.add(starcode(g,p,tuple(4+i for i in p)))

@lru_cache(None)
def pts(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def groups(p,S,f):
    z=[f]
    for v in S:z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z

@lru_cache(1200)
def masks(g):
    n=len(g)
    f=(1<<(1<<n))-1
    p=pts(n)
    ok=p[0]|p[1]|p[2]|p[3]
    for S in cc(range(n),5):
        d=B5[code(g,S)]
        if d:
            z=groups(p,S,f)
            for i in d:ok&=~z[i]
    return tuple(bits(ok))

vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]

@lru_cache(800)
def mobile(g):
    n=len(g)
    m=masks(g)
    out=((1<<len(m))-1)<<n
    F=out|((1<<n)-1)
    con=[sum(1<<(n+j) for j,b in enumerate(m) if b>>v&1) for v in range(n)]
    nb=[g[i]|1<<i|con[i] for i in range(n)]+[b|out for b in m]
    for S in cc(range(n),4):
        d=B4[code(g,S)]
        if d:
            z=groups(con,S,out)
            cut=[0]*16
            for i,j in d:cut[i]|=z[j]
            for i,b in enumerate(cut):
                if b:
                    for j in bits(z[i]):nb[j]&=~b
    for j in range(n,len(nb)):nb[j]|=1<<j
    C=list(cr(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
    mv=[tuple({ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))}) for c in C]
    req=[(ix[vac[(g[r]&15).bit_length()-1]],r) for r in range(4,n)]
    T=[F&~(nb[a]|nb[b]|nb[c]) for a,b,c in C]
    for t in range(1000):
        if 0 in T or any(not(T[i]>>r&1) for i,r in req):return t
        ds={}
        for b in set(T):
            z=0
            for v in bits(b):
                z|=nb[v]
                if z==F:break
            ds[b]=z
        D=[ds[b] for b in T]
        U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,mv)]
        if T==U:return None
        T=U
    raise AssertionError

def options(g):
    n=len(g)
    Q=code(g,range(4))
    colors=[tuple(r for r in range(4,n) if g[r]&15==1<<i) for i in range(4)]
    allowed=[[] for _ in range(4)]
    for m in masks(g):
        q=m&15
        if q&(q-1):continue
        i=q.bit_length()-1
        # The new vertex is declared winning; inspect every new transversal
        # of winning private vertices. All old transversals were checked.
        H=add(g,m)
        sets=[(n,) if i==j else colors[j] for j in range(4)]
        if any((Q,code(H,vs)) in badstar for vs in product(*sets)):continue
        allowed[i].append(m)
    roles=[]
    for r in range(4,n):
        for i in range(4):
            if g[r]&15==1<<i or any(g[r]>>w&1 for w in colors[i]):continue
            R=tuple(m for m in allowed[i] if m>>r&1)
            roles.append((len(R),r,i,R))
    return sorted(roles)

def search(label,budget):
    start=time.monotonic()
    stop=start+budget
    root=seed(*label)
    stats=Counter()
    def dfs(g,trail):
        if time.monotonic()>=stop:return ("timeout",trail)
        loss=mobile(g)
        if loss is not None:
            stats["pursuit loss",loss]+=1
            return None
        R=options(g)
        if not R:
            return ("closed private core, NOT evasion",trail)
        width,r,i,ms=R[0]
        if not width:
            stats["no compatible winning private reply"]+=1
            return None
        if len(g)>=14:
            return ("order limit, NOT elimination",trail)
        stats["branch",len(g)]+=1
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            ans=dfs(add(g,m),trail+[(r,i,m)])
            if ans is not None:return ans
        return None
    ans=dfs(root,[])
    return ans if ans is not None else "EXCLUDED",dict(stats),round(time.monotonic()-start,2)

for label in [(1,0,3),(2,0,3),(2,0,5),(2,0,7),(1,3,0),(1,3,3),
              (1,3,5),(2,2,4),(1,7,0),(1,7,3),(1,7,7)]:
    print(label,search(label,22),flush=True)
```
