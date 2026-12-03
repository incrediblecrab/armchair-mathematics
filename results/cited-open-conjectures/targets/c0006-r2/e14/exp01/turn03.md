```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter
import hashlib
from time import monotonic
from pysat.solvers import Solver

def words():
    edges = ((0,5),(1,5),(1,4),(2,4),(2,3))
    bad = [v for v in product((1,2,3), repeat=6)
           if all(v[i] >= v[j] for i,j in edges)]
    masks = [0]*4
    starts = ends = 0
    for t,v in enumerate(bad):
        starts |= 1 << (6*t)
        ends |= 1 << (6*t+5)
        for k,r in enumerate(v):
            masks[r] |= 1 << (6*t+k)
    def visit(w,state):
        if len(w)==14:
            yield w
        else:
            for r in (1,2,3):
                new = state | (((state<<1)|starts) & masks[r])
                if not new & ends:
                    yield from visit(w+(r,),new)
    return list(visit((),0))

I = range(14)
eid = {e:i for i,e in enumerate(C(I,2))}
six = list(C(I,6))
internal = [sum(1<<eid[e] for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in six]

def profiles(w):
    B = {(i,j) for i,j in eid if w[i]>=w[j]}
    increases = sum(1<<idx for e,idx in eid.items() if e not in B)
    pos = sorted({q & increases for q in internal}, key=lambda q:(q.bit_count(),q))
    assert 0 not in pos
    units = {q for q in pos if q.bit_count()==1}
    verts = [[i for i in I if w[i]==r] for r in (1,3)]
    p0,p1 = [],[]
    for i,a in enumerate(verts[0]):
        for j,c in enumerate(verts[1]):
            choices = [(1<<eid[a,b],1<<eid[b,c]) for b in range(a+1,c) if w[b]==2]
            if any(x in units and y in units for x,y in choices):
                p0.append((i,j))
                p1.append((i,j))
            elif choices:
                # To break every a-b-c path one may choose exactly one blue
                # edge per b and make every remaining increase red.
                if all(any((q & m)==q for q in pos)
                       for selection in product(*choices) for m in (sum(selection),)):
                    p1.append((i,j))
    L4 = {c for c,d in B}
    L5 = {b for b,c,d,e in C(I,4) if {(b,e),(c,e),(c,d)}<=B}
    R2 = {e for c,d,e in C(I,3) if {(c,e),(c,d)}<=B}
    R1 = {f for b,c,d,e,f in C(I,5) if {(b,f),(b,e),(c,e),(c,d)}<=B}
    def side(S,T):
        return tuple((len(v),tuple(k for k,i in enumerate(v) if i in S),
                      tuple(k for k,i in enumerate(v) if i in T)) for v in verts)
    return tuple(p0),tuple(p1),side(L4,L5),side(R2,R1),len(units)

@lru_cache(None)
def positives(left,right,offset):
    n,L4,L5 = left
    m,R2,R1 = right
    assert n<=5 and m<=5
    def V(i,j): return 1+offset+5*i+j
    clauses = set()
    for i,j in product(range(n),R1):
        clauses.add((V(i,j),))
    for a,b in C(range(n),2):
        for f in range(m):
            if b in L5:
                clauses.add((V(a,f),V(b,f)))
            for e in R2:
                if e<f:
                    clauses.add((V(a,f),V(b,e),V(b,f)))
    for a,b,c in C(range(n),3):
        for e,f in C(range(m),2):
            prefix = (V(a,f),V(b,e),V(b,f),V(c,e))
            if c in L4:
                clauses.add(prefix)
            for d in range(e):
                clauses.add(tuple(sorted((*prefix,V(c,d)))))
    kept = set()
    for cl in sorted(clauses,key=lambda c:(len(c),c)):
        if not any(sub in kept for k in range(1,len(cl)) for sub in C(cl,k)):
            kept.add(cl)
    return tuple(sorted(kept))

@lru_cache(None)
def negatives(lp,rp):
    return tuple((-1-5*a-f, -26-5*c-d) for a,c in lp for d,f in rp)

W = words()
assert len(W)==158 and W==sorted(set(W))
digest = hashlib.sha256("".join("".join(map(str,w))+"\n" for w in W).encode()).hexdigest()
print("Rebuilt lexicographic table:",len(W),"SHA256:",digest,flush=True)
D = [profiles(w) for w in W]
print("Individually forced red edges per half:",sorted(Counter(x[4] for x in D).items()),
      "\nForced 1-to-3 endpoint pairs, unit paths vs exact paths:",
      sorted(Counter((len(x[0]),len(x[1])) for x in D).items()),flush=True)
survivors = list(product(range(158),repeat=2))
for level in (0,1):
    if not survivors or (level and all(x[0]==x[1] for x in D)):
        break
    t0 = monotonic()
    answers = {}
    keep = []
    cost = Counter()
    for i,j in survivors:
        x,y = D[i],D[j]
        key = (x[level],x[2],y[level],y[3])
        if key not in answers:
            lp,(l1,l3),rp,(r1,r3) = key
            with Solver(name="m22",bootstrap_with=positives(l1,r3,0)) as s:
                s.append_formula(positives(l3,r1,25))
                s.append_formula(negatives(lp,rp))
                ok = s.solve()
                conf = s.accum_stats()["conflicts"]
            answers[key] = ok
            cost[("SAT" if ok else "UNSAT", "profiles")] += 1
            cost["conflicts"] += conf
            if not ok and conf==0:
                cost["UNSAT profiles without conflicts"] += 1
        if answers[key]:
            keep.append((i,j))
    print("Level",level,"input word pairs",len(survivors),"excluded",len(survivors)-len(keep),
          "remaining",len(keep),"stats",dict(cost),"seconds",round(monotonic()-t0,2),flush=True)
    survivors = keep
print("Remaining word pairs, first 20 (zero-based):",survivors[:20],
      "\nSHA256 of remaining list:",hashlib.sha256(
          "".join(f"{i} {j}\n" for i,j in survivors).encode()).hexdigest(),flush=True)
```
