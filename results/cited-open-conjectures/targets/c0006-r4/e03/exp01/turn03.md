```python
from itertools import combinations
from math import comb
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

deadline = monotonic() + 245

def instance(n, h):
    p = IDPool()
    E = {ij: p.id(("red", *ij)) for ij in combinations(range(n), 2)}
    C = []
    if n == h:
        # The ordered subgraph on the path itself: no positions in K23 are fixed.
        C.extend([E[i, i+1]] for i in range(n-1))
        C.extend([-E[a,b], -E[b,c], -E[c,d], -E[d,e], -E[a,e]]
                 for a,b,c,d,e in combinations(range(n), 5))
        C.extend([E[a,f], E[b,f], E[b,e], E[c,e], E[c,d]]
                 for a,b,c,d,e,f in combinations(range(n), 6))
        return C, E

    one = p.id("true")
    C.append([one])
    def add(*ls):
        if one not in ls:
            C.append([x for x in ls if x != -one])
    def v(*key):
        return p.id(key)

    for i,m,j in combinations(range(n), 3):
        add(-E[i,m], -E[m,j], v("P",i,j))
        if m-i >= 2 and j-m >= 2:
            add(-v("P",i,m), -v("P",m,j), -E[i,j])

    for b in range(1,n):
        for e in range(b+3,n-1):
            o, u = v("outer",b,e), v("inner",b,e)
            for f in range(e+1,n):
                for a in range(b):
                    add(E[a,f], E[b,f], o)
            for c,d in combinations(range(b+1,e),2):
                add(E[c,e], E[c,d], u)
            add(-o, -u, E[b,e])

    def T(j,r):
        if r <= 1: return one
        if r > min(j+1,h): return -one
        return v("rank_ge",j,r)

    for j in range(n):
        for r in range(2,min(j+1,h)+1):
            add(-T(j,r), T(j,r-1))
        ws = []
        for i in range(j):
            w = v("predecessor",i,j)
            ws.append(w)
            add(-w, E[i,j])
            for r in range(1,min(i+1,h)+1):
                add(-E[i,j], -T(i,r), T(j,r+1))
            for r in range(3,min(j+1,h)+1):
                add(-w, -T(j,r), T(i,r-1))
        add(-T(j,2), *ws)

    S = {r: {j:v("path",r,j) for j in range(r-1,n-h+r)}
         for r in range(1,h+1)}
    for r,row in S.items():
        add(*row.values())
        for j,s in row.items():
            add(-s,T(j,r))
            add(-s,-T(j,r+1))
            if r < h:
                for k,t in S[r+1].items():
                    if j < k: add(-s,-t,E[j,k])
                    else: add(-s,-t)
            if r+4 <= h:
                for k,t in S[r+4].items():
                    if k >= j+4: add(-s,-t,-E[j,k])
    return C,E

def certificate(n, mask):
    R = {e for i,e in enumerate(combinations(range(n),2)) if mask >> i & 1}
    red = sum(all(e in R for e in ((a,b),(b,c),(c,d),(d,e),(a,e)))
              for a,b,c,d,e in combinations(range(n),5))
    blue = sum(all(e not in R for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(range(n),6))
    ranks = []
    for j in range(n):
        ranks.append(1+max((ranks[i] for i in range(j) if (i,j) in R),default=0))
    return red,blue,ranks

def rup(C, proof):
    steps = 0
    with Solver(name="m22",bootstrap_with=C) as ck:
        for line in proof:
            if line.startswith("d"): continue
            ls = list(map(int,line.split()))
            assert ls and ls[-1] == 0
            c = ls[:-1]
            if ck.propagate(assumptions=[-x for x in c])[0]:
                return False,steps
            steps += 1
            if not c: return True,steps
            ck.add_clause(c)
        return not ck.propagate()[0],steps

def test(n,h,seconds):
    C,E = instance(n,h)
    remaining = deadline-monotonic()
    if remaining < 2: return None
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        timer = Timer(min(seconds,remaining),s.interrupt)
        timer.start()
        try:
            s.conf_budget(65000)
            result = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if result is None:
            print("UNKNOWN",n,h,"conflicts",s.accum_stats()["conflicts"],flush=True)
            return None
        if result:
            pos = set(s.get_model())
            mask = sum(1<<i for i,x in enumerate(E.values()) if x in pos)
            red,blue,ranks = certificate(n,mask)
            assert red == blue == 0 and max(ranks) == h
            print("SAT",n,h,hex(mask),f"MC5 {red}/{comb(n,5)}",
                  f"AP6 {blue}/{comb(n,6)}","ranks",ranks,flush=True)
            return True
        proof = s.get_proof() or []
        ok,steps = rup(C,proof)
        digest = sha256(("\n".join(proof)+"\n").encode()).hexdigest()
        print("UNSAT",n,h,"clauses",len(C),"RUP",ok,
              "additions",steps,"sha256",digest,flush=True)
        assert ok
        return False

# An impossible m-vertex backbone excludes every height >= m.
top = 18  # exact heights 19 through 23 were independently excluded in turn 1
for m in range(6,20):
    if monotonic() >= deadline: break
    if test(m,m,12) is False:
        top = min(top,m-1)
        print("backbone excludes all heights >=",m,flush=True)
        break

# For exact height h, retaining a whole longest path plus ANY n-h other
# vertices preserves exact height h. Thus UNSAT at n<=23 excludes h at 23.
excluded = []
found = False
for h in range(top,5,-1):
    if found or monotonic() >= deadline: break
    for n in sorted({min(23,h+2), min(23,h+5), 23}):
        if monotonic() >= deadline: break
        ans = test(n,h,15)
        if ans is False:
            excluded.append(h)
            print("projection excludes exact height",h,"at 23 via n =",n,flush=True)
            break
        if n == 23 and ans is True:
            found = True
            break
print("23-vertex witness:",found,
      "remaining heights not excluded:",sorted(set(range(6,top+1))-set(excluded)),
      flush=True)
```
