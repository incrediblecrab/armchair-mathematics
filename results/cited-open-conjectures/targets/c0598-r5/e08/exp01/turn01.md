```python
from itertools import combinations, permutations, islice
from collections import defaultdict
from time import monotonic
from pysat.solvers import Solver

# 0..3: cyclic rim; 4: x; 5+i: the private vertex of i.
pairs = list(combinations(range(4), 2))
def seed(m):
    A = [0]*9
    def edge(i,j):
        A[i] |= 1<<j
        A[j] |= 1<<i
    for i in range(4):
        edge(i,(i+1)%4)
        edge(i,4)
        edge(i,5+i)
    for k,(i,j) in enumerate(pairs):
        if m>>k & 1:
            edge(5+i,5+j)
    return A

def paths(A, length, starts=None, domain=None):
    n = len(A)
    full = (1<<n)-1
    if domain is None:
        domain = full
    def grow(p, available):
        if len(p)==length:
            yield p
            return
        v = p[-1]
        cand = A[v] & available
        nxt = available & ~A[v] & ~(1<<v)
        while cand:
            b = cand & -cand
            cand ^= b
            yield from grow(p+(b.bit_length()-1,), nxt)
    for v in range(n) if starts is None else starts:
        yield from grow((v,), domain & ~(1<<v))

def dihedral(m):
    vals = []
    for s in (-1,1):
        for t in range(4):
            mm = 0
            for k,(i,j) in enumerate(pairs):
                if m>>k & 1:
                    a,b = sorted(((s*i+t)%4,(s*j+t)%4))
                    mm |= 1<<pairs.index((a,b))
            vals.append(mm)
    return min(vals)

orbits = defaultdict(list)
for m in range(64):
    if next(paths(seed(m),6),None) is None:
        orbits[dihedral(m)].append(m)
print("private edge bit order:", pairs)
print("P6-free labeled seeds:",sum(map(len,orbits.values())),"of 64")
print("representative, multiplicity, deep rim contacts already present:")
for m,orb in sorted(orbits.items()):
    print(m,len(orb),[i for i in range(4)
                      if next(paths(seed(m),4,[i],0b1111<<5),None) is not None])

# An exhaustive bounded witness-union test. Existing private vertices and
# new vertices are equally eligible for every role. No rim-domination clause.
def test_size(extra, pending, stop):
    n = 9+extra
    H = range(5,n)
    E = {ij:k+1 for k,ij in enumerate(combinations(range(n),2))}
    def e(i,j): return E[min(i,j),max(i,j)]
    top = len(E)
    A0 = seed(0)
    out = {}
    with Solver(name='g4') as S:
        for i,j in E:
            if j<9 and i<5:
                S.add_clause([e(i,j) if A0[i]>>j & 1 else -e(i,j)])
            elif i==4:
                S.add_clause([-e(i,j)])
        for q in range(4):
            choices = []
            for u,v,w in permutations(H,3):
                if (u<9 and u!=5+q) or v==5+q or w==5+q:
                    continue
                top += 1
                choices.append(top)
                for lit in (e(q,u),e(u,v),e(v,w),-e(q,v),-e(q,w),-e(u,w)):
                    S.add_clause([-top,lit])
            S.add_clause(choices)
        for m in pending:
            ass = [(1 if (m>>k)&1 else -1)*e(5+i,5+j)
                   for k,(i,j) in enumerate(pairs)]
            while monotonic()<stop:
                if not S.solve(assumptions=ass):
                    out[m] = None
                    break
                model = set(S.get_model())
                A = [0]*n
                for (i,j),var in E.items():
                    if var in model:
                        A[i] |= 1<<j
                        A[j] |= 1<<i
                bad = list(islice((p for p in paths(A,6) if p[0]<p[-1]),128))
                if not bad:
                    witnesses = [next(paths(A,4,[q],sum(1<<v for v in H))) for q in range(4)]
                    out[m] = ([A[i]&((1<<i)-1) for i in range(9,n)],witnesses)
                    break
                for p in bad:
                    S.add_clause([(-1 if j==i+1 else 1)*e(p[i],p[j])
                                  for i,j in combinations(range(6),2)])
            else:
                break
    return out

pending = sorted(orbits)
stop = monotonic()+220
for extra in range(5):
    if not pending or monotonic()>=stop:
        break
    result = test_size(extra,pending,stop)
    print("extra",extra,"UNSAT",[m for m in result if result[m] is None],
          "unchecked",sorted(set(pending)-result.keys()),flush=True)
    for m,r in result.items():
        if r is not None:
            print("minimum extra",extra,"seed",m,"new backward masks",r[0],
                  "four paths",r[1],flush=True)
    pending = [m for m in pending if result.get(m) is None]
print("no depth realization found yet:",pending)
```
