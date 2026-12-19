```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict, deque
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In a triple-shared column, try all C's on satellites, all D's on cores.
# The projection onto core colours is exact for this restriction:
# a triangle extends iff its three anchors are not all A or all B,
# and at most one anchor per column can be D (distance exactly three).
# Multiple D's per long core are permitted in the second test.
def test(rows):
    n=sum(map(len,rows)); r=len(rows); k=n//3; N=n+3*k
    col=[[] for _ in range(k)]
    offset=0; rowvs=[]; g=[set() for _ in range(N)]
    def edge(i,j):
        assert i!=j and j not in g[i]
        g[i].add(j); g[j].add(i)
    for row in rows:
        vs=tuple(range(offset,offset+len(row))); offset+=len(row); rowvs.append(vs)
        assert len(row)==len(set(row)) and len(row)%2==1
        for i,(x,u) in enumerate(zip(row,vs)):
            col[x].append(u); edge(u,vs[i-1])
    for j,U in enumerate(col):
        assert len(U)==3
        for h,u in enumerate(U):
            edge(n+3*j+h,u); edge(n+3*j+h,n+3*j+(h+1)%3)
    assert all(len(a)==3 for a in g)
    pairs=[]
    for i in range(N):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        pairs.extend((i,j,d) for j,d in ds.items() if j>i)
    # List forward and reverse seed copies. Reverse copies have a central
    # satellite triangle whose three anchors all belong to triangular rows.
    R={u:i for i,V in enumerate(rowvs) for u in V}
    seeds=[tuple(sorted(set(V)|{n+3*j+h for j in row for h in range(3)}))
           for V,row in zip(rowvs,rows)]
    reverse=[j for j,U in enumerate(col) if all(len(rowvs[R[u]])==3 for u in U)]
    for j in reverse:
        seeds.append(tuple(sorted(set(range(n+3*j,n+3*j+3))|
                                  {v for u in col[j] for v in rowvs[R[u]]})))
    # All forward rows are pairwise nonadjacent core bags. An SDR from
    # rows to incident columns exists (>=3 occurrences/row, <=3/column).
    # D at the selected core anchor also hits every reverse seed, which
    # contains each of its three adjacent core triangles in its entirety.
    owner={}
    def augment(i,seen):
        for j in rows[i]:
            if j in seen: continue
            seen.add(j)
            if j not in owner or augment(owner[j],seen):
                owner[j]=i; return True
        return False
    assert all(augment(i,set()) for i in range(r))
    D={rowvs[i][rows[i].index(j)] for j,i in owner.items()}
    assert all(not D.isdisjoint(S) for S in seeds)
    assert not any(i in D and j in D for i,j,d in pairs)

    def verify(s):
        assert len(s)==N and all(s[i]!=s[j] or d>(1,1,2,3)[s[i]] for i,j,d in pairs)
        return ''.join('ABCD'[c] for c in s)
    def x(i,c): return 3*i+c+1
    F=[[x(i,c) for c in range(3)] for i in range(n)]
    for i in range(n):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(3),2))
    for i,j,d in pairs:
        if j>=n: continue
        F.append([-x(i,2),-x(j,2)])
        if d==1: F.extend([[-x(i,0),-x(j,0)],[-x(i,1),-x(j,1)]])
    for U in col:
        F.extend([[-x(i,c) for i in U] for c in (0,1)])
    single=[[-x(i,2),-x(j,2)] for V in rowvs for i,j in combinations(V,2)]
    for stage,extra in enumerate((single,[]),1):
        with Solver(name='g4',bootstrap_with=F+extra) as H:
            if not H.solve(): continue
            M=set(H.get_model())
        s=[next((0,1,3)[c] for c in range(3) if x(i,c) in M) for i in range(n)]
        for U in col:
            p=next(p for p in permutations((0,1,2)) if all(s[i]!=v for i,v in zip(U,p)))
            s.extend(p)
        return stage, len(reverse), verify(s), None
    # Full core-guided hitting-set test if the restricted template fails.
    def on(i): return 3*N+i+1
    F=[[-on(i),x(i,0),x(i,1),x(i,2)] for i in range(N)]
    bans=[[-i-1,-j-1] for i,j,d in pairs]
    for i,j,d in pairs:
        for c,h in enumerate((1,1,2)):
            if d<=h: F.append([-x(i,c),-x(j,c)])
    cuts=list(seeds)
    with Solver(name='g4',bootstrap_with=F) as A, Solver(name='g4',bootstrap_with=bans) as H:
        for S in cuts:
            assert not A.solve(assumptions=[on(i) for i in S])
            H.add_clause([i+1 for i in S])
        while H.solve():
            D={i-1 for i in H.get_model() if 1<=i<=N}
            if A.solve(assumptions=[on(i) for i in range(N) if i not in D]):
                M=set(A.get_model())
                s=[3 if i in D else next(c for c in range(3) if x(i,c) in M) for i in range(N)]
                return 3,len(reverse),verify(s),len(cuts)-len(seeds)
            S=tuple(sorted(a-on(0) for a in A.get_core()))
            cuts.append(S); H.add_clause([i+1 for i in S])
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
        print("COUNTEREXAMPLE rows",rows,"edges",[(i,j) for i,a in enumerate(g) for j in sorted(a) if i<j],
              "ABC-uncolourable subsets",cuts,flush=True)
        raise SystemExit

def canon(row):
    i=row.index(min(row)); q=tuple(row[i:]+row[:i])
    return min(q,(q[0],)+q[:0:-1])

# Exhaust incidence patterns AND orders up to independent relabellings of
# rows and columns. Stabilize each chosen cyclic order before choosing the
# next; additionally quotient equal-length row permutations at the leaves.
def layouts(ns):
    R=len(ns); k=sum(ns)//3
    triples=list(combinations(range(R),3))
    def incid(rem,t,degs,cs):
        if not rem:
            if not any(degs): yield tuple(cs)
            return
        for a in range(t,len(triples)):
            U=triples[a]; tmp=tuple(d-int(i in U) for i,d in enumerate(degs))
            if all(0<=d<rem for d in tmp):
                yield from incid(rem-1,a,tmp,cs+[U])
    perms=[p for p in permutations(range(R)) if all(ns[i]==ns[p[i]] for i in range(R))]
    for cs in incid(k,0,tuple(ns),[]):
        def tr(U,p): return tuple(sorted(p[i] for i in U))
        if any(tuple(sorted(tr(U,p) for U in cs))<cs for p in perms): continue
        groups=defaultdict(list)
        for j,U in enumerate(cs): groups[U].append(j)
        syms=[]
        from itertools import product
        for p in perms:
            if tuple(sorted(tr(U,p) for U in cs))!=cs: continue
            for a in product(*(permutations(groups[tr(U,p)]) for U in groups)):
                f=[None]*k
                for ids,q in zip(groups.values(),a):
                    for i,j in zip(ids,q): f[i]=j
                syms.append((p,tuple(f)))
        opts=[]
        for i in range(R):
            js=[j for j,U in enumerate(cs) if i in U]
            opts.append([(js[0],)+p for p in permutations(js[1:]) if p[0]<p[-1]])
        def rec(i,rows,fix):
            if i==R:
                for p,f in syms:
                    if all(j==p[j] for j in range(R)): continue
                    v=[None]*R
                    for j,row in enumerate(rows): v[p[j]]=canon(tuple(f[x] for x in row))
                    if tuple(v)<rows: return
                yield rows
                return
            seen=set()
            for row in opts[i]:
                if row in seen: continue
                new=[]
                for f in fix:
                    v=canon(tuple(f[x] for x in row)); seen.add(v)
                    if v==row: new.append(f)
                yield from rec(i+1,rows+(row,),new)
        yield from rec(0,(),[f for p,f in syms if list(p)==list(range(R))])

start=monotonic()
for ns in [(3,3,3,3),(3,3,3,3,3),(3,5,5,5),(3,3,3,5,7),(3,3,5,5,5)]:
    hist=Counter(); rev=Counter(); worst=None; complete=True
    for rows in layouts(ns):
        s,t,w,_=test(rows); hist[s]+=1; rev[t]+=1
        if worst is None or s>worst[0]: worst=(s,rows,w)
        if monotonic()-start>155: complete=False; break
    print("core sizes",ns,"complete",complete,"template stages",sorted(hist.items()),
          "reverse-seed histogram",sorted(rev.items()),"max-stage layout",worst,flush=True)
    if not complete: break

# Larger triple overlaps: with three long rows a single-D-per-row
# template eventually faces many simultaneous nonmonochromaticity tests.
rng=Random(261033803)
for n in (9,15,25,41,61,81,101):
    hist=Counter(); biggest=0; ex=None
    for trial in range(80):
        a=tuple(range(n))
        rows=(a,tuple(rng.sample(a,n)),tuple(rng.sample(a,n)))
        s,t,w,c=test(rows); hist[s]+=1
        if s>biggest: biggest=s; ex=(trial,Counter(w)['D'])
        if monotonic()-start>273: break
    print("three permuted rows",n,"stages",sorted(hist.items()),"max-stage (trial,D count)",ex,flush=True)
    if monotonic()-start>273: break
```
