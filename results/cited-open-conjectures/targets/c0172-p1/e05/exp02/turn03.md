```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Minisat22, Glucose4

F=[tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),(1,7,9),(7,9,13),(8,9,13),
 (1,8,9),(1,2,8),(2,8,10),(2,10,11),(4,11,12),(10,11,12),
 (6,10,12),(6,10,13),(6,7,13),(8,10,13)]]
K=(3,5,9)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
A=sum(1<<i for i,f in enumerate(F) if set(f).isdisjoint(K))
E=sorted({e for f in F for e in combinations(f,2)})
N=[sum(1<<(u^v^x) for u,v in E if x in (u,v)) for x in range(14)]
I=[sum(1<<i for i,f in enumerate(F) if set(e)<=set(f)) for e in E]
fan=[sum(1<<j for j,s in enumerate(I) if s>>i&1) for i in range(24)]
loss=[sum(1<<i for i,x in enumerate(K) if x in e) for e in E]
V=(1<<14)-1
assert len(E)==36 and len(set(F))==24 and all(s.bit_count()==2 for s in I)
assert [v for v,s in enumerate(N) if s.bit_count()==4]==list(K)
def trees():
    nb=N[:]
    for root in range(24):
        allowed=sum(1<<j for j,s in enumerate(I) if (s&-s)>=1<<root)
        out=[s&allowed for s in fan]
        def dfs(fs,cut,front,dem,k):
            if k>=2:
                yield fs,cut,nb,dem,k
            if k==12:
                return
            while front:
                b=front&-front
                front-=b
                j=b.bit_length()-1
                new=I[j]&~fs
                if not new or dem&loss[j]:
                    continue
                u,v=E[j]
                nb[u]^=1<<v
                nb[v]^=1<<u
                yield from dfs(fs|new,cut|b,front|out[new.bit_length()-1],dem|loss[j],k+1)
                nb[u]^=1<<v
                nb[v]^=1<<u
        yield from dfs(1<<root,0,out[root],0,0)

req=[set() for _ in N]
for i in bits(A):
    for u,v in combinations(F[i],2):
        req[u].add(v)
        req[v].add(u)
c=[0,1,2]+[-1]*11
order=[v for v in range(3,14) if v not in K]
def cmap(j):
    if j==len(order):
        if all(len({c[u] for u in bits(N[v])})>=3 for v in K):
            for cols in product(range(4),repeat=3):
                for v,x in zip(K,cols):
                    c[v]=x
                yield c[:]
        return
    v=order[j]
    blocked={c[u] for u in req[v]}
    for x in range(4):
        if x not in blocked:
            c[v]=x
            yield from cmap(j+1)
    c[v]=-1
maps=np.array(list(cmap(0)),dtype=np.uint8)
assert len(maps)==1792
cols=(np.uint8(1)<<maps.T).copy()
pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
full=(1<<len(maps))-1
@lru_cache(None)
def screen(s):
    if s.bit_count()<=1:
        return full
    m=np.bitwise_or.reduce(cols[list(bits(s))],axis=0)
    return int.from_bytes(np.packbits(pop[m]>=min(3,s.bit_count()),bitorder="little").tobytes(),"little")

def x(v,i): return 4*v+i+1
def base(s,n):
    for v in range(n):
        xs=[x(v,i) for i in range(4)]
        s.add_clause(xs)
        for a,b in combinations(xs,2):
            s.add_clause([-a,-b])
def starclauses(s,ne,prefix):
    k=min(3,ne.bit_count())
    if k>=2:
        for bad in combinations(range(4),k-1):
            s.add_clause(prefix+[x(u,i) for u in bits(ne) for i in range(4) if i not in bad])
def oracle():
    s=Minisat22()
    base(s,14)
    for v in range(3):
        for i in range(v+1,4):
            s.add_clause([-x(v,i)])
    for j,f in enumerate(F):
        for u,v in combinations(f,2):
            for i in range(4):
                s.add_clause([-57-j,-x(u,i),-x(v,i)])
    stars={}
    def solve(nb,fs,active):
        ass=[57+j for j in bits(fs)]
        for v in bits(active):
            ne=nb[v]
            if ne.bit_count()<2:
                continue
            if ne not in stars:
                t=81+len(stars)
                stars[ne]=t
                starclauses(s,ne,[-t])
            ass.append(stars[ne])
        if not s.solve(assumptions=ass):
            return None
        m=s.get_model()
        return tuple(next(i for i in range(4) if m[x(v,i)-1]>0) for v in range(14))
    return s,solve
def profile(c,nb,eligible):
    d=sum(1<<v for v,s in enumerate(nb) if len({c[u] for u in bits(s)})<min(3,s.bit_count()))
    r=sum(1<<j for j in bits(eligible) if len({c[u] for u in F[j]})<3)
    return d,r
def independent(nb,mark):
    adj=[set(bits(s)) for s in nb]
    for i in bits(mark):
        j=len(adj)
        adj.append(set(F[i]))
        for u in F[i]:
            adj[u].add(j)
    # A presence variable is permitted only if some neighbor has that color.
    n=len(adj)
    with Glucose4() as s:
        base(s,n)
        for v,ne in enumerate(adj):
            p=[4*n+4*v+i+1 for i in range(4)]
            for i,t in enumerate(p):
                s.add_clause([-t]+[x(u,i) for u in ne])
            for q in combinations(p,5-min(3,len(ne))):
                s.add_clause(list(q))
        return s.solve()
@lru_cache(None)
def table(h):
    tot=1<<h
    allm=(1<<tot)-1
    return allm,[allm//((1<<(2*b))-1)*(((1<<b)-1)<<b) for b in (1<<j for j in range(h))]
def resolve(nb,eligible):
    c=solve(nb,eligible,V)
    if c is not None:
        assert profile(c,nb,eligible)==(0,0)
        return 'local',1,None
    ff=list(bits(eligible))
    allm,inc=table(len(ff))
    hits=[0]*14
    for j,i in enumerate(ff):
        for v in F[i]:
            hits[v]|=inc[j]
    left=allm
    profs=[]
    while left:
        idx=left.bit_length()-1
        mark=sum(1<<ff[j] for j in bits(idx))
        cov={v for i in bits(mark) for v in F[i]}
        c=solve(nb,mark,V^sum(1<<v for v in cov))
        if c is None:
            assert not independent(nb,mark)
            return 'ZERO',len(profs),mark
        d,r=profile(c,nb,eligible)
        ok=allm
        for j,i in enumerate(ff):
            if r>>i&1: ok &= ~inc[j]
        for v in bits(d): ok &= hits[v]
        assert ok>>idx&1
        profs.append((idx,''.join(map(str,c)),tuple(bits(d)),tuple(bits(r)),(left&ok).bit_count()))
        left &= ~ok
    return 'cover',len(profs),profs

hist=Counter()
tight=None
z=0
s,solve=oracle()
for fs,cut,nb,dem,k in trees():
    w=full
    for v in (3,5,9,1,4,7,8,11,12,13,0,2,6,10):
        w &= screen(nb[v])
        if not w: break
    elig=A&~fs
    if w:
        mode,nr='global',1
    else:
        if z and z%3000==0:
            s.delete()
            s,solve=oracle()
        z+=1
        mode,nr,detail=resolve(nb,elig)
        if mode=='ZERO':
            print("INDEPENDENT ZERO", [E[j] for j in bits(cut)], [F[i] for i in bits(detail)],flush=True)
            break
        if mode=='cover' and (tight is None or nr>tight[0]):
            tight=(nr,[E[j] for j in bits(cut)],[tuple(bits(nb[v])) for v in K],
                   [(i,F[i]) for i in bits(elig)],detail)
    hist[mode,nr,'cuts']+=1
    hist[mode,nr,'masks']+=1<<elig.bit_count()
else:
    print("G14 enumeration complete")
print("mode, witnesses, cuts, masks",
      [(a,b,hist[a,b,'cuts'],hist[a,b,'masks']) for a,b in sorted({(x,y) for x,y,_ in hist})])
print("tightest nonuniversal cover",tight)
```
