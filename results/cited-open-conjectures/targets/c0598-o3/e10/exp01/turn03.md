```python
import itertools as I, time, networkx as nx
from functools import lru_cache
from collections import Counter, defaultdict

start = time.monotonic()
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def mask(q): return sum(1 << v for v in q)
def join(q):
    s = 0
    for v in q: s |= v
    return s
def ix(x,y):
    if x > y: x,y = y,x
    return y*(y-1)//2+x
@lru_cache(None)
def pairs(n): return tuple((x,y) for y in range(n) for x in range(y))
def code(A,Q):
    return sum(((A[Q[x]] >> Q[y]) & 1) << j for j,(x,y) in enumerate(pairs(len(Q))))
@lru_cache(None)
def col(n,j):
    k = 1 << j
    s = ((1 << k)-1) << k
    for i in range(j+1,n): s |= s << (1 << i)
    return s
@lru_cache(12000)
def pat(n,Q,p):
    s = (1 << (1 << n))-1
    for j,x in enumerate(Q):
        s &= col(n,x) if (p >> j)&1 else ~col(n,x)
    return s

paths = {mask(ix(x,y) for x,y in zip(p,p[1:]))
         for p in I.permutations(range(6)) if p[0]<p[-1]}
assert len(paths)==360
F = [defaultdict(set) for c in range(7)]
one = defaultdict(set)
two = defaultdict(lambda:defaultdict(set))
for e in paths:
    for c in range(7):
        coord = tuple(ix(x,y) for x,y in pairs(6) if x>=c)
        F[c][e & ~mask(coord)].add(sum(((e>>j)&1)<<i for i,j in enumerate(coord)))
    one[e&1023].add(e>>10)
    if e>>14: two[e&63][(e>>6)&15].add((e>>10)&15)

atlas = {i:g for i,g in enumerate(nx.graph_atlas_g())
         if len(g)==6 and nx.is_connected(g) and g.number_of_edges()<15}
assert len(atlas)==111
def skeleton(i):
    g=atlas[i]
    priv=tuple(sorted(set(g)-set(nx.articulation_points(g))))
    A=[mask(g[v]) for v in range(6)]+[1<<v for v in priv]
    for j,v in enumerate(priv,6): A[v]|=1<<j
    return A,priv
def pin(i,w):
    A,priv=skeleton(i)
    for b in bits(w):
        x,y=pairs(len(priv))[b]
        A[6+x]|=1<<(6+y)
        A[6+y]|=1<<(6+x)
    return A
def enumerate_roots():
    records=[]
    stats=Counter()
    for i,g in atlas.items():
        A,P=skeleton(i)
        ends={(p[0],p[-1]) for p in I.permutations(range(6),4)
              if p[0]<p[-1] and code(A,p)==37}
        tag="path" if ends else "cograph"
        stats[tag,"core"]+=1
        d=len(pairs(len(P)))
        good=(1<<(1<<d))-1
        for Q in I.combinations(range(len(A)),6):
            c=sum(v<6 for v in Q)
            pats=F[c].get(code(A,Q))
            if pats:
                tail=Q[c:]
                coords=tuple(ix(tail[x]-6,tail[y]-6) for x,y in pairs(len(tail)))
                for p in pats: good &= ~pat(d,coords,p)
            if not good: break
        if any(x not in P or y not in P for x,y in ends):
            assert not good
            stats[tag,"cut_endpoint"]+=1
        if not good: continue
        assert all(not(good & ~col(d,ix(P.index(x),P.index(y)))) for x,y in ends)
        stats[tag,"admitting_core"]+=1
        stats[tag,"labeled"]+=good.bit_count()
        perms=[tuple(ix(P.index(f[P[x]]),P.index(f[P[y]])) for x,y in pairs(len(P)))
               for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        rem=set(bits(good))
        while rem:
            w=min(rem)
            ones=tuple(bits(w))
            orb={mask(p[b] for b in ones) for p in perms}
            assert orb<=rem
            rem-=orb
            records.append((i,w,tag))
            stats[tag,"orbits"]+=1
    return records,stats

def types(A):
    n=len(A)
    V=((1<<(1<<n))-1) & ~pat(n,tuple(range(6)),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(code(A,Q),()): V &= ~pat(n,Q,p)
    return V
def connected(A,s):
    t=s & -s
    while True:
        u=t | (s & join(A[v] for v in bits(t)))
        if u==t: return t==s
        t=u
def obligations(A,V):
    n=len(A)
    full=(1<<n)-1
    for Q in I.combinations(range(n),5):
        s=mask(Q)
        if (s|join(A[v] for v in Q))==full and connected(A,s):
            yield Q, V & pat(n,Q,0)
def game(A,V):
    n=len(A)
    ts=list(bits(V))
    full=(1<<(n+len(ts)))-1
    out=full^((1<<n)-1)
    inc=[mask(n+h for h,t in enumerate(ts) if t>>v&1) for v in range(n)]
    R=[A[v]|(1<<v)|inc[v] for v in range(n)]+[out|t for t in ts]
    C=list(I.combinations_with_replacement(range(n),3))
    S=[full & ~(R[a]|R[b]|R[c]) for a,b,c in C]
    hist=[sum(s.bit_count() for s in S)]
    if not all(S): return True,C[S.index(0)],hist
    for Q in I.combinations(range(n),4):
        rows=two.get(code(A,Q))
        if not rows: continue
        groups=[out]
        for v in Q: groups=[g & ~inc[v] for g in groups]+[g & inc[v] for g in groups]
        for a,bs in rows.items():
            drop=join(groups[b] for b in bs)
            if drop:
                for h in bits(groups[a]): R[h] &= ~drop
    assert all(r>>v&1 for v,r in enumerate(R))
    ci={c:j for j,c in enumerate(C)}
    step=[list(bits(A[v]|(1<<v))) for v in range(n)]
    moves=[{ci[tuple(sorted(t))] for t in I.product(step[a],step[b],step[c])}
           for a,b,c in C]
    while True:
        pre={s:join(R[v] for v in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]
        N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        hist.append(sum(s.bit_count() for s in N))
        if not all(N): return True,C[N.index(0)],hist
        if N==S: return False,min(s.bit_count() for s in N),hist
        S=N

records,stats=enumerate_roots()
print("ENUM",sorted(stats.items()),"seconds",round(time.monotonic()-start,1),flush=True)
tally=Counter()
surv=[]
for j,(i,w,tag) in enumerate(records):
    if time.monotonic()-start>258: break
    A=pin(i,w)
    V=types(A)
    best=min(obligations(A,V),key=lambda z:z[1].bit_count(),default=(None,None))
    if best[1]==0:
        tally[tag,"CDS"]+=1
    else:
        won,o,h=game(A,V)
        tally[tag,"game_win" if won else "open"]+=1
        if not won:
            surv.append((i,w,V.bit_count(),o,None if best[1] is None else best[1].bit_count(),h))
    if (j+1)%100==0: print("PROGRESS",j+1,sorted(tally.items()),flush=True)
print("DONE",sum(tally.values()),"/",len(records),sorted(tally.items()),flush=True)
print("UNCLASSIFIED START",records[sum(tally.values()):][:1])
print("OPEN ids/masks",[(i,w) for i,w,*_ in surv])
print("OPEN examples (atlas,mask,types,smallest game row,smallest obligation,round totals)",surv[:15])
```
