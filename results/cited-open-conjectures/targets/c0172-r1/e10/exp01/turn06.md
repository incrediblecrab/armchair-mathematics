```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Minimize the actual shared-word conflict, not a surrogate such as a
# proper-coloring obstruction. Retain exactly two untouched components.
F0=[(0,1,7),(0,7,6),(1,2,8),(1,8,7),(2,3,8),(3,9,8),(3,4,10),
    (3,10,9),(4,5,10),(5,11,10),(6,7,13),(6,13,12),(7,8,14),
    (7,14,13),(8,9,15),(8,15,14),(9,10,15),(10,16,15),(10,11,16),(11,17,16)]
P=(5,11,17,16,15,14,13,12,6)
for i,(v,w) in enumerate(zip(P,P[1:])):
    F0.extend(((v,w,20+i),(18,v,20+i),(w,18,20+i)))
F0.append((18,5,19))
def faces(fs):
    return tuple(sorted(tuple(sorted(f)) for f in fs))
def state(fs,a,b):
    return faces(fs),tuple(sorted(a)),tuple(sorted(b))
seed=state(F0,range(18,28),(0,1,2,3,4,9))
def conn(S,N):
    if not S:return False
    done=set(); stack=[next(iter(S))]
    while stack:
        x=stack.pop()
        if x not in done:
            done.add(x);stack.extend((N[x]&S)-done)
    return done==S

@lru_cache(maxsize=16384)
def topology(F):
    # A connected triangulated 2-manifold, one boundary cycle and chi=1
    # is a disk. Vertex links exclude pinches after a contraction.
    E=Counter();N=defaultdict(set);lk=defaultdict(lambda:defaultdict(set))
    for f in F:
        for i,v in enumerate(f):
            a,b=f[i-1],f[i-2]
            lk[v][a].add(b);lk[v][b].add(a)
        for v,w in combinations(f,2):
            E[v,w]+=1;N[v].add(w);N[w].add(v)
    V=set(N)
    if not V or len(V)-len(E)+len(F)!=1 or max(E.values())>2:return
    rim=tuple(e for e,m in E.items() if m==1)
    if not rim or not conn(V,N):return
    outer=defaultdict(set)
    for x,y in rim:outer[x].add(y);outer[y].add(x)
    if any(len(z)!=2 for z in outer.values()) or not conn(set(outer),outer):return
    for v in V:
        q=lk[v];ds=Counter(map(len,q.values()))
        if ds[1]!=(2 if v in outer else 0) or ds[1]+ds[2]!=len(q) or not conn(set(q),q):return
    return V,N,tuple(E),rim

def spec(g):
    F,A,B=g
    t=topology(F)
    if not t:return
    V,N,E,rim=t;a=set(A);b=set(B)
    if not a or not b or not (a|b)<=V or a&b or not conn(a,N) or not conn(b,N):return
    if not any((v in a and w in a) or (v in b and w in b) for v,w in rim):return
    pa=set.union(*(N[v] for v in a))-a
    pb=set.union(*(N[v] for v in b))-b
    if pa&b:return
    sh=tuple(sorted(pa&pb))
    if not 2<=len(sh)<=6:return
    M=tuple(f for f in F if (a|b).isdisjoint(f))
    if not M or set.union(*(set(f) for f in M))!=V-a-b:return
    return V,N,sh,M,tuple(sorted(pa|pb))

def lit(v,c):return 4*v+c+1
def basic(V):
    for v in V:
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2):
            yield [-lit(v,c),-lit(v,d)]
def demand(S):
    for bad in combinations(range(4),min(3,len(S))-1):
        yield [lit(v,c) for v in S for c in range(4) if c not in bad]
@lru_cache(None)
def words(k):
    if k==0:return [()]
    return [p+(c,) for p in words(k-1) for c in range(min(3,max(p,default=-1)+1)+1)]
def solver(g,sp):
    V,N,sh,M,ports=sp
    h=4*(max(V)+1)+1
    s=Solver(name='g3',bootstrap_with=basic(V))
    for v,w in {e for f in M for e in combinations(f,2)}:
        for c in range(4):s.add_clause([-lit(v,c),-lit(w,c)])
    for i,comp in enumerate(g[1:]):
        for v in comp:
            for cl in demand(N[v]):s.add_clause([-(h+i)]+cl)
    return s,h
counters=Counter()
@lru_cache(maxsize=160000)
def conflict(g):
    sp=spec(g)
    if sp is None:return
    V,N,sh,M,_=sp;counters['valid']+=1
    s,h=solver(g,sp)
    try:
        for w in words(len(sh)):
            pin=[lit(v,c) for v,c in zip(sh,w)]
            if (not s.solve(assumptions=pin+[h,h+1])
                and s.solve(assumptions=pin+[h,-(h+1)])
                and s.solve(assumptions=pin+[-h,h+1])):
                # If actually empty without the pin, independently verify below.
                return (len(V)+len(M),len(V),len(sh),w,s.solve(assumptions=[h,h+1]))
    finally:s.delete()

def children(g):
    F,A,B=g;V,N,E,rim=topology(F)
    a=set(A);b=set(B)
    for v in V:
        fs=tuple(f for f in F if v not in f)
        yield fs,tuple(sorted(a-{v})),tuple(sorted(b-{v}))
    for x,y in E:
        if (x in a and y in b) or (y in a and x in b):continue
        fs=faces(tuple(x if v==y else v for v in f) for f in F if not(x in f and y in f))
        if len(set(fs))!=len(fs):continue
        aa=a-{x,y};bb=b-{x,y}
        tags={1 if v in a else 2 if v in b else 0 for v in (x,y)}
        for tag in tags:
            yield fs,tuple(sorted(aa|({x} if tag==1 else set()))),tuple(sorted(bb|({x} if tag==2 else set())))
    # Shorten a component without deleting its vertex if all newly touched
    # vertices still get a centered face. This cannot remove a real solution.
    for i,C in enumerate((a,b)):
        if len(C)<=1:continue
        for v in C:
            if i==0:yield F,tuple(sorted(a-{v})),B
            else:yield F,A,tuple(sorted(b-{v}))

def changed_embedding(g):
    F,A,B=g;V,N,E,rim=topology(F)
    byedge=defaultdict(list)
    for f in F:
        for i,v in enumerate(f):byedge[f[i-2],f[i-1]].append(v)
    # Use sorted undirected keys (the cyclic iteration above is not sorted).
    byedge.clear()
    for f in F:
        for e in combinations(f,2): byedge[e].append(next(v for v in f if v not in e))
    for (x,y),z in byedge.items():
        if len(z)!=2:continue
        u,v=z
        if u==v or u in N[v]:continue
        fs=faces([f for f in F if not(x in f and y in f)]+[(u,v,x),(u,v,y)])
        yield fs,A,B

rng=Random(60104)
t0=monotonic()
best=seed;bestinfo=conflict(seed)
assert bestinfo and bestinfo[-1]
print("SEED",bestinfo,flush=True)
beam=[seed];seen={seed};stale=0
for step in range(32):
    found=[]
    for g in beam:
        if monotonic()-t0>156:break
        candidates=list(children(g))
        if step>=4:candidates+=list(changed_embedding(g))
        rng.shuffle(candidates)
        for u in candidates:
            if u in seen:continue
            seen.add(u)
            d=conflict(u)
            if d is not None:
                if not d[-1]:
                    best=u;bestinfo=d;break
                found.append((d[:2],rng.random(),u))
                if d[:2]<bestinfo[:2]:
                    best=u;bestinfo=d
        if not bestinfo[-1]:break
    if not bestinfo[-1] or monotonic()-t0>156 or not found:break
    found.sort()
    # Diverse trajectories; keep a few runners-up instead of just greedy moves.
    beam=[u for _,_,u in found[:9]]
    if len(found)>9:
        beam += [u for _,_,u in rng.sample(found[9:],min(5,len(found)-9))]
print('EXPLORED',len(seen),'valid_masks',counters['valid'],'best',bestinfo,flush=True)

# Relabel the smallest retained example compactly and count exact rows of
# the *whole* port union, retaining a common global permutation.
V=sorted(topology(best[0])[0]);rel={v:i for i,v in enumerate(V)}
g=state((tuple(rel[v] for v in f) for f in best[0]),
        [rel[v] for v in best[1]],[rel[v] for v in best[2]])
F,A,B=g
V,N,sh,M,ports=spec(g);n=len(V)
s,h=solver(g,(V,N,sh,M,ports))
es={e for f in M for e in combinations(f,2)}
large=max(V)+1
H=Solver(name='g3',bootstrap_with=basic(set(ports)|set.union(*(set(f) for f in M))))
for v,w in es:
    for c in range(4):H.add_clause([-lit(v,c),-lit(w,c)])
for c,v in enumerate(M[0]):H.add_clause([lit(v,c)])
def canonical(q):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in q)
seenrows=set();table=defaultdict(Counter)
while H.solve():
    model=set(H.get_model())
    row=tuple(next(c for c in range(4) if lit(v,c) in model) for v in ports)
    H.add_clause([-lit(v,c) for v,c in zip(ports,row)])
    key=canonical(row)
    if key in seenrows:continue
    seenrows.add(key)
    pin=[lit(v,c) for v,c in zip(ports,key)]
    x=s.solve(assumptions=pin+[h,-(h+1)])
    y=s.solve(assumptions=pin+[-h,h+1])
    assert (x and y)==s.solve(assumptions=pin+[h,h+1])
    word=canonical(key[ports.index(v)] for v in sh)
    table[word][int(x)+2*int(y)]+=1
H.delete();s.delete()

# Independent CNF: demands on the expanded open neighborhoods; no proper
# edges or centering lemma in this verification. Check each conflict row.
adj=[set(N[v]) for v in range(n)]
for f in M:
    c=len(adj);adj.append(set(f))
    for v in f:adj[v].add(c)
def original(pin,enA,enB):
    active=set(range(len(adj)))
    if not enA:active-=set(A)
    if not enB:active-=set(B)
    with Solver(name='m22',bootstrap_with=basic(range(len(adj)))) as t:
        for v in active:
            for cl in demand(adj[v]):t.add_clause(cl)
        if not t.solve(assumptions=pin):return None
        mod=set(t.get_model())
        colors=[next(c for c in range(4) if lit(v,c) in mod) for v in range(len(adj))]
        assert all(len({colors[w] for w in adj[v]})>=min(3,len(adj[v])) for v in active)
        return ''.join(map(str,colors))
print('SMALL_EXAMPLE',dict(F=F,A=A,B=B,M=[F.index(f) for f in M],ports=ports,shared=sh,
                            expanded_order=len(adj),unrestricted_witness=original([],True,True)))
print('PORT_COUNTS_BY_SHARED_WORD (neither, A only, B only, both)',
      {w:tuple(tab[t] for t in range(4)) for w,tab in sorted(table.items())})
for word,counts in sorted(table.items()):
    if counts[1] and counts[2] and not counts[3]:
        pin=[lit(v,c) for v,c in zip(sh,word)]
        print('INDEPENDENT_PINNED',word,'A_only',original(pin,True,False),
              'B_only',original(pin,False,True),'both',original(pin,True,True))
```
