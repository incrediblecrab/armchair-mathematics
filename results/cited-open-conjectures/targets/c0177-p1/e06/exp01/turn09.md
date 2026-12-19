```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from random import Random
from time import monotonic
from math import prod
from pysat.solvers import Solver

# Add arbitrary edges to the union of two overlapping seeds, without new
# vertices. Only unused triangle ports have spare degree, so the added
# edges form a matching. Test all such matchings, not just the bare unions.
def supports(n,r):
    group=[tuple((h+s*i)%n for i in range(n)) for s in (-1,1) for h in range(n)]
    for S in combinations(range(n),r):
        images=[tuple(sorted(g[i] for i in S)) for g in group]
        if S==min(images): yield S,[g for g,T in zip(group,images) if T==S]

def overlaps(m,n):
    for r in range(1,m+1):
        for L,LG in supports(m,r):
            for R,RG in supports(n,r):
                if m==n and L>R: continue
                seen=set()
                for P in permutations(R):
                    for T in product(('X','T'),repeat=r):
                        key=tuple(zip(L,P,T))
                        if key in seen: continue
                        for g in LG:
                            for h in RG:
                                z=tuple(sorted((g[i],h[j],t) for i,j,t in key))
                                seen.add(z)
                                if m==n and L==R:
                                    seen.add(tuple(sorted((j,i,t) for i,j,t in z)))
                        yield key

def build(m,n,key):
    g=[set() for _ in range(m+n)]
    def edge(i,j):
        assert i!=j and j not in g[i]
        g[i].add(j); g[j].add(i)
    for a,k in ((0,m),(m,n)):
        for i in range(k): edge(a+i,a+(i+1)%k)
    private=[]; tips=[]; used=set()
    seeds=[set(range(m)),set(range(m,m+n))]
    for i,j,t in key:
        j+=m; a=len(g); k=4 if t=='X' else 3
        g.extend(set() for _ in range(k))
        for u,v in ([(0,2),(0,3),(1,2),(1,3),(2,3)] if t=='X'
                    else [(0,1),(0,2),(1,2)]):
            edge(a+u,a+v)
        edge(i,a); edge(j,a+1); used.update((i,j))
        for h in (0,1):
            seeds[h].update((a+h,a+2,a+3) if t=='X' else range(a,a+3))
        if t=='T': tips.append(a+2)
    for i in range(m+n):
        if i in used: continue
        a=len(g); g.extend(set() for _ in range(3))
        edge(a,a+1); edge(a,a+2); edge(a+1,a+2); edge(i,a)
        private.append((a,a+1,a+2)); seeds[int(i>=m)].update(range(a,a+3))
    assert {u for u,b in enumerate(g) if len(b)==2}==set(tips)|{v for _,x,y in private for v in (x,y)}
    return g,private,tips,seeds

def matchings(xs):
    if not xs: yield (); return
    a=xs[0]
    for j in range(1,len(xs)):
        for q in matchings(xs[1:j]+xs[j+1:]):
            yield ((a,xs[j]),)+q

def addlinks(g,M):
    h=[set(a) for a in g]
    for u,v in M:
        if min(u,v)>=0:
            assert u!=v
            h[u].add(v); h[v].add(u)
    assert max(map(len,h))<=3
    return h

def near(g):
    out=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        out.extend((i,j,d) for j,d in ds.items() if j>i)
    return out

def verify(s,pairs):
    assert all(s[i]!=s[j] or d>(1,1,2,3)[s[i]] for i,j,d in pairs)

def colour(g,private,tips,seeds):
    n=len(g); pairs=near(g); x=lambda i,c:4*i+c+1
    F=[[x(i,c) for c in range(4)] for i in range(n)]
    for i,j,d in pairs:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    F.extend([x(i,3) for i in S] for S in seeds)
    # Private triangles have C on the port facing their core and A,B on
    # their two free ports. Each free shared-triangle tip must also be low.
    fixed=[[x(a,2)] for a,b,c in private]
    fixed += [[x(i,0),x(i,1)] for i in tips+[v for a,b,c in private for v in (b,c)]]
    for stage,extra in ((1,fixed),(2,[])):
        with Solver(name='g4',bootstrap_with=F+extra) as H:
            if not H.solve(): continue
            M=set(H.get_model())
        s=[next(c for c in range(4) if x(i,c) in M) for i in range(n)]
        # No at-most-one clauses are needed for unrestricted variables.
        # For a pinned private C, choose the requested colour explicitly.
        if stage==1:
            for a,b,c in private: s[a]=2
        verify(s,pairs)
        return stage,s
    # Only unrestricted UNSAT can produce a counterexample.
    on=lambda i:3*n+i+1
    v=lambda i,c:3*i+c+1
    ABC=[[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(n)]
    for i,j,d in pairs:
        ABC.extend([-v(i,c),-v(j,c)] for c,h in enumerate((1,1,2)) if d<=h)
    cuts=[sorted(S) for S in seeds]
    with Solver(name='g4',bootstrap_with=ABC) as A, Solver(name='g4',bootstrap_with=[
        [-i-1,-j-1] for i,j,d in pairs]) as H:
        for S in cuts: H.add_clause([i+1 for i in S])
        while H.solve():
            D={i-1 for i in H.get_model() if 1<=i<=n}
            assert not A.solve(assumptions=[on(i) for i in range(n) if i not in D])
            S=sorted(z-on(0) for z in A.get_core()); cuts.append(S)
            H.add_clause([i+1 for i in S])
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
    print("COUNTEREXAMPLE edges",[(i,j) for i,b in enumerate(g) for j in sorted(b) if i<j],
          "ABC-uncolourable subsets",cuts,flush=True)
    raise SystemExit

# Matching edges plus private low-low edges form alternating paths and
# even cycles. Each path with two shared tips has odd length, so replace
# it by a single virtual edge. Any partial matching of tips extends to a
# full one (one dummy if odd). High-colour safety after lifting: the only
# possible new conflict across low-low links is D-low-low-D. A private
# free port has no D neighbour, and direct tip-tip links were tested.
rng=Random(261033803)
def exercise_lift(g,private,tips,M,s):
    sticks=[(b,c) if rng.getrandbits(1) else (c,b) for a,b,c in private]
    rng.shuffle(sticks)
    paths=[[u,v] for u,v in M]; actual=[]
    if paths:
        for b,c in sticks:
            p=rng.choice(paths); p[-1:-1]=[b,c]
        for p in paths: actual.extend(zip(p[::2],p[1::2]))
    elif sticks:
        actual=[(v,sticks[(j+1)%len(sticks)][0]) for j,(u,v) in enumerate(sticks)]
    f=addlinks(g,actual)
    free=tips+[v for a,b,c in private for v in (b,c)]
    low={v:set() for v in free}
    for u,v in actual+[(b,c) for a,b,c in private]:
        if min(u,v)>=0: low[u].add(v); low[v].add(u)
    signs={v:s[v] for v in tips}; q=list(tips)
    def propagate(q):
        for u in q:
            for v in low[u]:
                if v in signs: assert signs[v]==1-signs[u]
                else: signs[v]=1-signs[u]; q.append(v)
    propagate(q)
    for u in free:
        if u not in signs: signs[u]=0; propagate([u])
    z=s.copy()
    for u,c in signs.items(): z[u]=c
    verify(z,near(f))

start=monotonic()
for m,n in ((3,3),(3,5),(3,7),(5,5),(5,7),(3,9),(5,9),(7,7)):
    hist=Counter(); covered=0; basecount=0; lifted=0; failures=Counter(); ex=None; complete=True
    for key in overlaps(m,n):
        g,private,tips,seeds=build(m,n,key)
        ts=tips+([-1] if len(tips)%2 else [])
        allgood=True
        for M in matchings(tuple(ts)):
            stage,s=colour(addlinks(g,M),private,tips,seeds)
            hist[stage]+=1
            if stage==2:
                allgood=False
                failures[len(key),len(tips)]+=1
                if ex is None: ex=(key,M,''.join('ABCD'[c] for c in s))
            else:
                exercise_lift(g,private,tips,M,s); lifted+=1
        if allgood:
            f=2*len(private)+len(ts)
            covered+=prod(range(1,f,2))  # pairings of labelled ports, not graph isomorphism classes
        basecount+=1
        if monotonic()-start>267: complete=False; break
    print("rows",m,n,"complete",complete,"bare overlap orbits",basecount,
          "projected completion stages",sorted(hist.items()),"lift checks",lifted,
          "full labelled port pairings covered on all-good bases",covered,
          "template failures by (shared,whole triangles)",sorted(failures.items()),
          "first template-only failure",ex,flush=True)
    if not complete: break
```
