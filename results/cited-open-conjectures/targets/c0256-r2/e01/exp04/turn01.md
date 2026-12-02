```python
from itertools import combinations_with_replacement
from threading import Timer
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
deadline = start + 255
proved = {}

def rows(N):
    return [list(range(r, N, 24)) for r in range(24)]

def endpoints(N, A):
    result = []
    for row in rows(N):
        ts = [t for t, a in enumerate(row) if a in A]
        assert not ts or ts == list(range(ts[0], ts[-1] + 1))
        result.append((ts[0], ts[-1] + 1) if ts else (0, 0))
    return result

def witnesses(N, A):
    for x, y, z in combinations_with_replacement(sorted(A), 3):
        if all(v % N in A for v in (x+y, x+z, y+z, x+y+z)):
            yield x, y, z

def edge(N, x, y, z):
    return tuple(sorted({x, y, z, (x+y)%N, (x+z)%N, (y+z)%N, (x+y+z)%N}))

def search(N, o, e):
    pool = IDPool(start_from=N+1)
    with Solver(name='cadical195') as S:
        S.add_clause([-1])  # variable a+1 denotes membership of a
        for row in rows(N):
            # A rise from 0 to 1 is forbidden if an earlier 1 exists.
            for j in range(1, len(row)-1):
                for a in row[:j]:
                    S.add_clause([-(a+1), row[j]+1, -(row[j+1]+1)])
        for p, k in [(1,o), (0,e)]:
            v = [a+1 for a in range(p,N,2)]
            for c in CardEnc.equals(v, bound=k, vpool=pool, encoding=EncType.totalizer).clauses:
                S.add_clause(c)
        d = 4
        while d <= N//2:
            M = N//d
            if M in proved:
                v = [a+1 for a in range(0,N,d)]
                for c in CardEnc.atmost(v, bound=proved[M], vpool=pool, encoding=EncType.totalizer).clauses:
                    S.add_clause(c)
            d *= 2
        seen = set()
        def add(E):
            if 0 not in E and E not in seen:
                S.add_clause([-(a+1) for a in E])
                seen.add(E)
        for x in range(1,N):
            for y in range(1,N):
                add(edge(N,x,x,y))
        # Start with all constraints in the even subgroup and, at small
        # orders, all constraints in the whole group.
        v = range(1,N) if N <= 64 else range(2,N,2)
        for x,y,z in combinations_with_replacement(v,3):
            add(edge(N,x,y,z))
        iterations = 0
        while monotonic() < deadline:
            timer = Timer(max(0.01, deadline-monotonic()), S.interrupt)
            timer.daemon = True
            timer.start()
            try:
                ans = S.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if ans is not True:
                print("case",N,o,e,"UNSAT" if ans is False else "UNKNOWN",
                      "edges",len(seen),"refinements",iterations,"sec",round(monotonic()-start,1),flush=True)
                return ans
            A = {v-1 for v in S.get_model() if 1 <= v <= N}
            E = {edge(N,*w) for w in witnesses(N,A)}
            if not E:
                print("COUNTEREXAMPLE",N,len(A),"odd",o,"endpoints",endpoints(N,A),
                      "unordered generator witnesses",len(E),flush=True)
                return True
            for f in E:
                add(f)
            iterations += 1
        print("case",N,o,e,"UNKNOWN: deadline",flush=True)
        return None

print("QE availability", {p:bool(find_spec(p)) for p in ("islpy","z3")},
      {p:find_library(p) for p in ("isl","z3")},flush=True)
for N in (2,4,8,16,32,64,128):
    A = {a for a in range(N) if a%2 or a%8 == 4}
    count = sum(1 for _ in witnesses(N,A))
    assert count == 0 and len(A) == 5*N//8
    print("lower",N,len(A),"cube triples",count,flush=True)
    target = len(A)+1
    if 2*N//3 < target:
        proved[N] = len(A)
        print("upper",N,"Meng integer bound",proved[N],flush=True)
        continue
    # Scaling the even section by 1/2 preserves the 24-interval
    # property: in row s its old row is 2s mod 24, sampled at stride 2.
    # Deleting an occupied endpoint preserves the family, so it
    # suffices to search size exactly target. Proposition 2 gives 3o<N.
    cases = range(max(0,target-proved[N//2]), min((N-1)//3,target)+1)
    complete = True
    for o in cases:
        ans = search(N,o,target-o)
        if ans is not False:
            complete = False
            break
    if not complete:
        break
    proved[N] = len(A)
    print("exact maximum",N,proved[N],flush=True)
print("certified maxima",proved,flush=True)
```
