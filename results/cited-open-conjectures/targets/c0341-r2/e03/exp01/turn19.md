```python
import itertools as it
from collections import Counter, defaultdict, deque
from functools import cache
import networkx as nx
from pysat.solvers import Solver

# All chain lengths: prove or disprove ordinary AND folded Petersen extension
# on every rim. A folded vertex has all neighbors colored with the same pair.
colors = list(it.combinations(range(5), 2))
target = [{j for j,b in enumerate(colors) if set(a).isdisjoint(b)} for a in colors]
adjacent = [(i,j) for i in range(10) for j in target[i]]
perms = [tuple(colors.index(tuple(sorted((p[a],p[b])))) for a,b in colors)
         for p in it.permutations(range(5))]
A,B = adjacent[0]
normalize = {(a,b):next(p for p in perms if (p[a],p[b])==(A,B)) for a,b in adjacent}

def words(p):
    if len(p)==7:
        if p[0] in target[p[-1]]:
            yield tuple(p)
    else:
        for v in target[p[-1]]:
            yield from words(p+[v])
W = sorted({min(tuple(p[v] for v in w) for p in perms) for w in words([0])})
assert len(W)==14

def path(g,u,v,d):
    p = (u,)+tuple(range(len(g),len(g)+d-1))+(v,)
    nx.add_path(g,p)
    return p

def square(g,L,R,y):
    return {(i,j):path(g,L[i],R[j],3 if y and (i^j)==y-1 else 1)
            for i,j in it.product(range(2),repeat=2)}

def X(v,c):
    return 1+10*v+c

def cnf(g,contexts):
    cs = []
    for v in g:
        cs.append([X(v,c) for c in range(10)])
        cs.extend([-X(v,a),-X(v,b)] for a,b in it.combinations(range(10),2))
    for u,v in g.edges:
        cs.extend([-X(u,a)]+[X(v,b) for b in target[a]] for a in range(10))
    for (u,v),rel in contexts:
        cs.extend([-X(u,a),-X(v,b)] for a,b in it.product(range(10), repeat=2)
                  if not rel>>(10*a+b)&1)
    return cs

def solve(sol,g,pins):
    if not sol.solve(assumptions=[X(v,c) for v,c in pins]):
        return False
    m = {i for i in sol.get_model() if i>0}
    c = [next(j for j in range(10) if X(v,j) in m) for v in range(len(g))]
    assert all(c[u] in target[c[v]] for u,v in g.edges)
    assert all(c[v]==j for v,j in pins)
    return True

def boundary(g,ctx,E):
    # Return exact color-pair relations: plain, fold E0, fold E1. The
    # marked endpoint and its common neighbor color are fixed to A and B.
    out = []
    with Solver(name='g4',bootstrap_with=cnf(g,ctx)) as sol:
        for fold in (None,0,1):
            pins = [] if fold is None else [(E[fold],A)]+[(v,B) for v in g[E[fold]]]
            m = 0
            for a,b in it.product(range(10),repeat=2):
                if fold is not None and (a,b)[fold]!=A:
                    continue
                if solve(sol,g,pins+[(E[0],a),(E[1],b)]):
                    m |= 1<<(10*a+b)
            out.append(m)
    return tuple(out)

def init(y):
    g = nx.empty_graph(2)
    path(g,0,1,3 if y else 5)
    return y,boundary(g,[],(0,1))

@cache
def extend(y,rel,z):
    g = nx.empty_graph(5)
    square(g,(0,1),(2,3),y)
    path(g,3,4,1 if y or z else 3)
    # Both new exposed vertices are distinct from the old exposed vertices.
    # All their prefix neighbors lie in this explicit transition gadget.
    return z,boundary(g,[((0,1),rel)],(2,4))

states = {init(y) for y in range(3)}
q = deque(states)
ntrans = 0
while q:
    y,(rel,_,_) = q.popleft()
    for z in range(3):
        if y and z:
            continue
        st = extend(y,rel,z)
        ntrans += 1
        if st not in states:
            states.add(st)
            q.append(st)
    assert len(states)<100
ctx = {y:[rs for typ,rs in states if typ==y] for y in range(3)}
print("all-length context states, transitions; (plain, fold-first, fold-second) "
      "endpoint pair counts per type:",len(states),ntrans,
      {y:sorted(tuple(m.bit_count() for m in rs) for rs in v) for y,v in ctx.items()},
      flush=True)

def via(p,i):
    return p[i,0][::-1]+p[i,1][1:]

def cycle(*ps):
    assert all(p[-1]==ps[(i+1)%len(ps)][0] for i,p in enumerate(ps))
    f = tuple(u for p in ps for u in p[:-1])
    assert len(f)==len(set(f))==7
    return f

def capsite(y):
    g = nx.empty_graph(4)
    L,R = (0,1),(2,3)
    p = square(g,L,R,y)
    c = path(g,3,2,3 if y else 5)
    return g,[cycle(via(p,i),c) for i in range(2)],[L]

def joinsite(y,z):
    g = nx.empty_graph(7)
    L,R,S,T = (0,1),(2,3),(2,4),(5,6)
    p = square(g,L,R,y)
    s = square(g,T,S,z)
    c = path(g,3,4,1 if y or z else 3)
    return g,[cycle(via(p,i),c,via(s,j)[::-1]) for i,j in it.product(range(2),repeat=2)],[L,T]

def check(kind,local,rels,stats,missing):
    g,fs,ends = local
    # In a folded query, require the same neighbor color on BOTH sides of
    # each terminal. Ordinary queries may not substitute for this test.
    variants = [None]+[v for end in ends for v in end]
    for v0 in variants:
        contexts = [(end,rs[1+end.index(v0)] if v0 in end else rs[0])
                    for end,rs in zip(ends,rels)]
        with Solver(name='g4',bootstrap_with=cnf(g,contexts)) as sol:
            for f in fs:
                for w in W:
                    if v0 is None:
                        ok = solve(sol,g,list(zip(f,w)))
                        stats[kind,"ordinary",ok] += 1
                        if not ok:
                            missing.append((kind,f,w,None))
                    for j,v in enumerate(f):
                        if w[j-1]!=w[(j+1)%7]:
                            continue
                        which = v if any(v in end for end in ends) else None
                        if which!=v0:
                            continue
                        p = normalize[w[j],w[j-1]]
                        pins = [(u,p[c]) for u,c in zip(f,w)]+[(u,B) for u in g[v]]
                        ok = solve(sol,g,pins)
                        stats[kind,"folded",ok] += 1
                        if not ok:
                            missing.append((kind,f,w,j))

stats = Counter()
missing = []
for y in range(3):
    for r in ctx[y]:
        check("cap",capsite(y),[r],stats,missing)
        for z in range(3):
            if not (y and z):
                for s in ctx[z]:
                    check("join",joinsite(y,z),[r,s],stats,missing)
print("exact cap/join ordinary and folded extensions:",dict(sorted(stats.items())),
      "first failure:",missing[:1],flush=True)

# Check the geometric ingredients of the arbitrary-contact pair argument.
# Endpoints of a rim arc avoiding the other block are cofacial there.
# Short odd walks force equal arc lengths, with parity specifying which
# of the two arcs on the second facial heptagon replaces the first.
for a,b in it.product(range(1,7),repeat=2):
    if a%2==b%2:
        assert (min(a+7-b,7-a+b)>=7)==(a==b)
nwords = Counter()
for marks in range(2,8):
    for M in it.combinations(range(7),marks):
        ds = [(M[(i+1)%marks]-v)%7 for i,v in enumerate(M)]
        assert sum(ds)==7 and min(ds)>0
        nwords[marks] += 1
print("checked marked-heptagon subsets by size:",dict(nwords),
      "foldable Petersen-word orbits at each marked position:",
      [sum(w[i-1]==w[(i+1)%7] for w in W) for i in range(7)])
```
