```python
from pathlib import Path
import runpy

root = Path("mc6_ap6_halves_kjwwzfrj").resolve()
assert (root/"experiment.py").is_file()
src = r'''
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
from time import monotonic
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent

def profile(w):
    I = range(14)
    B = {(i,j) for i,j in C(I,2) if w[i]>=w[j]}
    # An AP6 with exactly one edge not forced blue forces that edge red.
    R = set()
    for a,b,c,d,e,f in C(I,6):
        rem = {(a,f),(b,f),(b,e),(c,e),(c,d)} - B
        if len(rem)==1:
            R.update(rem)
    verts = [[i for i in I if w[i]==r] for r in (1,3)]
    paths = tuple((p,q) for p,a in enumerate(verts[0])
                  for q,c in enumerate(verts[1])
                  if any((a,b) in R and (b,c) in R for b in range(a+1,c)))
    # Eligibility of the innermost cut endpoint for each possible split.
    L4 = {c for c,d in B}
    L5 = {b for b,c,d,e in C(I,4) if {(b,e),(c,e),(c,d)}<=B}
    R2 = {e for c,d,e in C(I,3) if {(c,e),(c,d)}<=B}
    R1 = {f for b,c,d,e,f in C(I,5) if {(b,f),(b,e),(c,e),(c,d)}<=B}
    def side(S,T):
        return tuple((len(v),tuple(k for k,i in enumerate(v) if i in S),
                      tuple(k for k,i in enumerate(v) if i in T)) for v in verts)
    return (paths,side(L4,L5)), (paths,side(R2,R1)), len(R)

@lru_cache(None)
def positives(left,right,offset):
    n,L4,L5 = left
    m,R2,R1 = right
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
    # Every clause is the projection of an actual AP6 whose internal edges
    # are forced blue. Keep just the inclusion-minimal clauses.
    kept = set()
    for cl in sorted(clauses,key=lambda c:(len(c),c)):
        if not any(sub in kept for k in range(1,len(cl)) for sub in C(cl,k)):
            kept.add(cl)
    return tuple(sorted(kept))

def negative(lp,rp):
    return [(-1-5*a-f, -26-5*c-d) for a,c in lp for d,f in rp]

def instance(l,r):
    lp,(l1,l3) = l
    rp,(r1,r3) = r
    return positives(l1,r3,0) + positives(l3,r1,25), negative(lp,rp)

def main():
    words = [tuple(map(int,s)) for s in (ROOT/"words.txt").read_text().split()]
    assert len(words)==158 and all(set(w)=={1,2,3} for w in words)
    data = [profile(w) for w in words]
    L = Counter(d[0] for d in data)
    R = Counter(d[1] for d in data)
    print("Distinct left/right forced-edge profiles:",len(L),len(R),
          "of 158 each; forced internal red edges:",dict(sorted(Counter(d[2] for d in data).items())),
          flush=True)
    stats = Counter()
    survivor = []
    t0 = monotonic()
    for i,(l,lmult) in enumerate(L.items()):
        for j,(r,rmult) in enumerate(R.items()):
            pos,neg = instance(l,r)
            with Solver(name="m22",bootstrap_with=pos) as s:
                s.append_formula(neg)
                sat = s.solve()
                conflicts = s.accum_stats()["conflicts"]
            stats[("SAT" if sat else "UNSAT","profiles")] += 1
            stats[("SAT" if sat else "UNSAT","word pairs")] += lmult*rmult
            if not sat and conflicts==0:
                stats["UNSAT with zero solver conflicts, word pairs"] += lmult*rmult
            if sat:
                survivor.append((i,j))
    print("Relaxation results:",dict(stats),"seconds:",round(monotonic()-t0,2),flush=True)
    print("SAT here means only that individually forced internal colours did not suffice.",flush=True)
    sur = set(survivor)
    li = {l:i for i,l in enumerate(L)}
    ri = {r:i for i,r in enumerate(R)}
    pairs = [(i,j) for i,x in enumerate(data) for j,y in enumerate(data)
             if (li[x[0]],ri[y[1]]) in sur]
    (ROOT/"profile_survivors.txt").write_text("".join(f"{i} {j}\n" for i,j in pairs))
    print("Surviving original word pairs (zero-based), first 12:",pairs[:12],flush=True)

if __name__=="__main__":
    main()
'''
(root/"profiles.py").write_text(src)
runpy.run_path(str(root/"profiles.py"), run_name="__main__")
```
