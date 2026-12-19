```python
from itertools import combinations as C, combinations_with_replacement as R, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# The outstanding K6 seed has a rainbow clique P of six private witnesses.
# Choose, over ALL such cliques and single private substitutions, the minimum
# t = number of the other five witnesses adjacent to the substitute.
# If t<5, name the minimizing substitute 12, of color 0. If t=5, EVERY
# cross-color private edge exists: starting from P one can successively
# replace all six choices without ever breaking the clique.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s ^= v
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def add(g,m): return tuple(v|(((m>>i)&1)<<len(g)) for i,v in enumerate(g))+(m,)
def color(m):
    q=m&63
    return q.bit_length()-1 if q.bit_count()==1 else -1
Q=range(6); E=list(C(Q,2))
seed=tuple((63^(1<<i))|(1<<(6+i)) for i in Q)+tuple(((63^(1<<i))<<6)|(1<<i) for i in Q)
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(Q):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    one[proj(e,slots(C(range(5),2)))].add(proj(e,slots((i,5) for i in range(5))))
    h=proj(e,slots(C(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][h][u].add(v)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=8000)
def cube(n,S,h):
    z=(1<<(1<<n))-1
    for i,s in enumerate(S): z &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return z
def components(g,S):
    s=bm(S); cs=[]
    while s:
        v=s&-s
        while True:
            z=v
            for i in bits(v): z|=s&~g[i]
            if z==v: break
            v=z
        cs.append(v); s^=v
    return cs

def violates(g,t):
    if not t: return False
    cs=[[i for i in range(6,len(g)) if color(g[i])==k] for k in Q]
    if t==5:
        return any(not(g[i]>>j&1) for a,b in E for i in cs[a] for j in cs[b])
    for v in product(*cs):
        if not all(g[v[i]]>>v[j]&1 for i,j in E): continue
        mask=bm(v)
        for i,L in enumerate(cs):
            other=mask^(1<<v[i])
            if any((g[u]&other).bit_count()<t for u in L): return True
    return False

def run(t,selfbit):
    g=seed if t==5 else add(seed,1|(selfbit<<6)|(((1<<t)-1)<<7))
    assert not violates(g,t)
    n=len(g); low=(1<<n)-1
    ok=((1<<(1<<n))-1)&~cube(n,tuple(Q),0)
    for S in C(range(n),5):
        for h in one.get(pat(g,S),()): ok&=~cube(n,S,h)
    M=[m for m in bits(ok) if color(m)<0 or not violates(add(g,m),t)]
    l=len(M); F=(1<<l)-1
    seen=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    cl=[v|1<<i for i,v in enumerate(g)]
    rel=[[F]*l for _ in range(2)]
    for S in C(range(n),4):
        k=pat(g,S)
        if all(k not in d for d in two): continue
        gs=[F]
        for s in S: gs=[v&~seen[s] for v in gs]+[v&seen[s] for v in gs]
        for b in (0,1):
            for a,ks in two[b].get(k,{}).items():
                z=0
                for k1 in ks: z|=gs[k1]
                if z:
                    for j in bits(gs[a]): rel[b][j]&=~z
    private=[(j,m) for j,m in enumerate(M) if color(m)>=0]
    if t:
        for a,(i,m) in enumerate(private):
            h=add(g,m)
            for j,v in private[:a]:
                # Same-color witnesses can compete as clique member and
                # substitute, so include these pairs too.
                for link in (0,1):
                    if rel[link][i]>>j&1 and violates(add(h,v|(link<<n)),t):
                        rel[link][i]&=~(1<<j); rel[link][j]&=~(1<<i)
    compat=[x|y|1<<i for i,(x,y) in enumerate(zip(*rel))]
    adj=[s|(seen[i]<<n) for i,s in enumerate(cl)]+[
        m|((y|1<<i)<<n) for i,(m,y) in enumerate(zip(M,rel[1]))]
    def contains(v):
        z=F
        for i in bits(v): z&=seen[i]
        return z
    def union_cover(rows,src,target):
        acc=0
        for i in bits(src):
            acc|=rows[i]
            if acc&target==target: break
        return acc
    must={}; cond=set()
    def obligation(z,desc): must.setdefault(z,desc)
    # Conditional on the earlier <=5 reductions and the nonclique balanced
    # 6-set eliminations. S with one unknown u has a balanced split exactly
    # when some 3-subset of S is complete to both u and the other two.
    for k in range(2,7):
        for S in C(range(n),k):
            v=low; z=F
            for i in S: v&=~cl[i]; z&=~seen[i]
            cs=components(g,S)
            if k<=5 and k>=3 and not v and (k==3 or len(cs)>1):
                obligation(z,("small",S))
            if k==6 and not v and len(cs)<6 and any(
                sum(c.bit_count() for c in L)==3 for k1 in range(1,4) for L in C(cs,k1)):
                obligation(z,("nonclique33",S))
            if k<=4:
                ap=contains(v)
                if k!=2:
                    h=0
                    for c in cs: h|=contains(c)
                    ap&=h
                if ap: cond.add((ap,z))
            if k==5:
                ap=0; s=bm(S)
                for L in C(S,3):
                    m=bm(L); rest=s^m
                    if all(cl[i]&rest==rest for i in L): ap|=contains(m)
                if len(cs)==5: ap &= ~contains(s)
                ap&=contains(v)
                if ap: cond.add((ap,z))
    Cs=list(R(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=F
    while True:
        old=pool
        for z in must:
            targets=pool&~z; src=pool&z
            if not src: return len(M),pool.bit_count(),"obligation",must[z]
            if targets: pool &= ~targets|union_cover(compat,src,targets)
        for ap,z in cond:
            targets=ap&pool
            if targets: pool &= ~targets|union_cover(rel[0],z&pool,targets)
        if pool!=old: continue
        full=low|(pool<<n); T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            H={}
            for v in set(T):
                H[v]=union_cover(adj,v,full)
            U=[]
            for v,ds in zip(T,moves):
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if U==T: break
            T=U
        if not all(T): return len(M),pool.bit_count(),"empty opening",Cs[T.index(0)]
        nold=len(must)
        for c,s in zip(Cs,T):
            if not s&low: obligation(s>>n,("opening",c))
        if len(must)==nold: break
    # For each Q opening, enforce all of its game replies IN THE SAME graph
    # at pairwise type-coexistence level. Count roots still supported.
    best=None
    for c in C(Q,3):
        d0=pos[c]; alive=[]
        for j in bits(T[d0]):
            coexist=full if j<n else low|(compat[j-n]<<n)
            if all(adj[j]&T[d]&coexist for d in moves[d0]):
                alive.append(("named",j) if j<n else ("new",M[j-n]))
        if best is None or len(alive)<best[0]: best=(len(alive),c,alive[:8])
    k,desc,z=min(((z&pool).bit_count(),desc,z&pool) for z,desc in must.items())
    return len(M),pool.bit_count(),"live relaxation",(best,(k,desc,[M[i] for i in bits(z)][:10]))
start=monotonic()
for t,selfbit in [(5,0)]+[(t,s) for t in range(5) for s in (0,1)]:
    print("min-substitution",t,selfbit,run(t,selfbit),"elapsed",round(monotonic()-start,1),flush=True)
```
