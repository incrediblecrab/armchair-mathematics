```python
from itertools import combinations, product
from collections import Counter
from math import perm
from pysat.solvers import Solver

O, L, R = (0,2,8,3), (0,1,7,3), (1,4,8,7)
F = [(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8)]
colors = range(4)

def build(lengths, cap, calibration=False):
    faces, frames, paths, guards = [], [], [], []
    n = 0
    def new():
        nonlocal n
        n += 1
        return n-1
    def triangle(a,b,c,guard):
        if not guard:
            faces.append((a,b,c))
            return
        g = new()
        guards.append((g,a,b,c))
        faces.extend([(a,b,g),(b,c,g),(c,a,g)])
    def path(q,m,guard):
        a,x,b,y = q
        p = [x]+[new() for _ in range(m-1)]+[y]
        paths.append(p)
        for u,v in zip(p,p[1:]):
            triangle(a,u,v,guard)
            triangle(b,u,v,guard)
    seam = None
    for m in lengths:
        ids = {} if seam is None else dict(zip(O,seam))
        for v in range(9):
            if v not in ids:
                ids[v] = new()
        fr = tuple(ids[i] for i in range(9))
        frames.append(fr)
        for tri in F:
            faces.append(tuple(fr[i] for i in tri))
        path(tuple(fr[i] for i in R),m,True)
        seam = tuple(fr[i] for i in L)
    # A one-edge path draws the diagonal between positions 1 and 3.
    q = seam[1:]+seam[:1] if cap == '07' else seam
    path(q,1,calibration)
    N = [set() for _ in range(n)]
    incidence = Counter()
    for a,b,c in faces:
        assert len({a,b,c}) == 3
        for u,v in [(a,b),(b,c),(c,a)]:
            N[u].add(v)
            N[v].add(u)
            incidence[tuple(sorted((u,v)))] += 1
    rim = tuple(frames[0][i] for i in O)
    assert {e for e,k in incidence.items() if k==1} == {
        tuple(sorted((rim[i],rim[(i+1)%4]))) for i in range(4)}
    assert max(incidence.values()) == 2 and n-len(incidence)+len(faces)==1
    return N,frames,paths,guards

def lit(v,c):
    return 1+4*v+c

def encode(N):
    clauses = []
    for v,nb in enumerate(N):
        clauses.append([lit(v,c) for c in colors])
        clauses.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(colors,2))
        t = min(len(nb),3)
        if t:
            for forbidden in combinations(colors,t-1):
                clauses.append([lit(u,c) for u in nb for c in colors if c not in forbidden])
    return clauses

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

def word(w):
    return ''.join(map(str,w))

def model(s,n):
    pos = set(x for x in s.get_model() if x>0)
    return [next(c for c in colors if lit(v,c) in pos) for v in range(n)]

def check(N,c):
    seen = [len({c[u] for u in nb}) for nb in N]
    assert all(k >= min(3,len(nb)) for k,nb in zip(seen,N))
    return dict(sorted(Counter(seen).items()))

N,frames,_,_ = build([1],'07',True)
types = {(0,1,0,1):'A',(0,1,0,2):'B',(0,1,2,1):'C',(0,1,2,3):'D'}
support = Counter()
marked = tuple(sorted(set(L+R)))
with Solver(name='g3',bootstrap_with=encode(N)) as s:
    while s.solve():
        c = model(s,len(N))
        check(N,c)
        support[types[canon(c[i] for i in L)]+types[canon(c[i] for i in R)]] += 1
        s.add_clause([-lit(i,c[i]) for i in marked])
print('Calibration: labeled assignments on the union of the two rims, by joint type:',dict(support))
assert set(support)=={'DB'}

reps = sorted({canon(w) for w in product(colors,repeat=4)})
for cap in ['07','13']:
    for ms in product([2,3],repeat=3):
        N,frames,paths,guards = build(ms,cap)
        accepted = []
        sample = None
        with Solver(name='g3',bootstrap_with=encode(N)) as s:
            for w in reps:
                if s.solve(assumptions=[lit(frames[0][i],c) for i,c in zip(O,w)]):
                    c = model(s,len(N))
                    for g,a,b,d in guards:
                        c[g], = set(colors)-{c[a],c[b],c[d]}
                    hist = check(N,c)
                    accepted.append(w)
                    if sample is None:
                        sample = ([word(c[i] for i in fr) for fr in frames],
                                  [word(c[i] for i in p[1:-1]) for p in paths[:-1]],hist)
        print(cap,word(ms),'n',len(N),'free labeled root words',
              sum(perm(4,len(set(w))) for w in accepted),'orbits',[word(w) for w in accepted])
        if cap=='07' and ms==(2,2,2):
            print('Witness: frame words outside-in, R path internal words, open-neighborhood histogram:',sample)
```
