```python
from itertools import combinations, permutations
from functools import reduce
from operator import or_, and_
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
import numpy as np

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def union(it):
    return reduce(or_,it,0)
A0 = M.copy()
for i,s in enumerate(M):
    for j in bits(s):
        A0[j] |= 1<<i
B = len(A0)
N0 = [s|1<<i for i,s in enumerate(A0)]

# Exact one-extra-mobile-turn extension test. There is NO ambient order bound:
# use a role for the common robber reply q, and at most one further role for
# each required next response. If real roles overlap, make adjacent true twins.
# P6 is prime, so this preserves induced-P6 exclusion; avoidance of seed cops
# and domination by D are preserved as well. Conversely a SAT graph realizes
# the whole finite tactic, not just independently compatible neighborhood types.
def p6s(A):
    V = (1<<len(A))-1
    N = [s|1<<i for i,s in enumerate(A)]
    def walk(p,av):
        v = p[-1]
        if len(p)==5:
            for j in bits(av&A[v]&~((1<<(p[0]+1))-1)):
                yield p+(j,)
        else:
            for j in bits(av&A[v]):
                yield from walk(p+(j,),av&~N[v])
    for i in range(len(A)):
        yield from walk((i,),V^(1<<i))

def solve_case(omit,T,secs):
    C = tuple(i for i in range(4) if i!=omit)
    r = 4+omit
    assert any(all(N0[c]>>t&1 for c,t in zip(C,p)) for p in permutations(T))
    # After q replies to T, choose ANY pair to freeze, then move the other
    # cop to ANY seed neighbor (or pass). All those choices use the SAME q.
    demands = sorted({tuple(sorted(T[:k]+(w,)+T[k+1:]))
                      for k in range(3) for w in bits(N0[T[k]])})
    q = B
    end = monotonic()+secs
    S = Glucose4()
    ids = {}
    def edge(a,b):
        assert a!=b
        t = min(a,b),max(a,b)
        if t not in ids:
            ids[t] = len(ids)+1
        return ids[t]
    n = 0
    def vertex():
        nonlocal n
        i = n
        n += 1
        for j in range(i):
            edge(i,j)
        if i>=B:
            S.add_clause([edge(i,j) for j in range(4)])
        return i
    for i in range(B):
        vertex()
        for j in range(i):
            S.add_clause([(1 if M[i]>>j&1 else -1)*edge(i,j)])
    assert vertex()==q
    S.add_clause([edge(q,r)])
    for t in set(T):
        S.add_clause([-edge(q,t)])
    assigned = set()
    cuts = iters = 0
    try:
        while monotonic()<end:
            S.conf_budget(1800)
            ok = S.solve_limited()
            if ok is None:
                continue
            if not ok:
                return 'UNSAT',n,len(demands),len(assigned),cuts,None
            iters += 1
            A = [0]*n
            truth = {v for v in S.get_model() if v>0}
            for (a,b),v in ids.items():
                if v in truth:
                    A[a] |= 1<<b
                    A[b] |= 1<<a
            N = [s|1<<i for i,s in enumerate(A)]
            added = 0
            for p in p6s(A):
                # Base-base literals are fixed and can be dropped.
                S.add_clause([(-1 if A[a]>>b&1 else 1)*edge(a,b)
                              for a,b in combinations(p,2) if max(a,b)>=B])
                added += 1
                if added==100:
                    break
            cuts += added
            if added:
                continue
            missing = [U for U in demands if not N[q]&~union(N[u] for u in U)]
            if not missing:
                return 'SAT',n,len(demands),len(assigned),cuts,A
            # One at a time: an added role can already serve many other moves.
            U = missing[0]
            assert U not in assigned
            assigned.add(U)
            v = vertex()
            S.add_clause([edge(q,v)])
            for u in set(U):
                S.add_clause([-edge(v,u)])
        return 'UNKNOWN',n,len(demands),len(assigned),cuts,None
    finally:
        S.delete()

def certificate(A,T):
    n = len(A)
    V = (1<<n)-1
    N = [s|1<<i for i,s in enumerate(A)]
    assert not list(p6s(A))
    q = B
    frozen = []
    for k in range(3):
        a,b = T[:k]+T[k+1:]
        rem = V & ~(N[a]|N[b])
        safe = [rem & ~s for s in N]
        x = safe
        surv = []
        while True:
            surv.append(int(bool(x[T[k]]>>q&1)))
            w = [union(N[j] for j in bits(s)) for s in x]
            y = [reduce(and_,(w[j] for j in bits(N[c])),s) for c,s in enumerate(safe)]
            if x==y:
                break
            x = y
        frozen.append(surv)
    z = np.array(N,dtype=np.uint64)
    safe = np.uint64(V)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
    tri = tuple(np.array([(i,j,k) for k in range(n) for j in range(k+1)
                          for i in range(j+1)]).T)
    hist = []
    x = safe
    while True:
        t = x[tri]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,z[i],out=w,where=(x&np.uint64(1<<i))!=0)
        for axis in range(3):
            y = np.moveaxis(w,axis,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[list(bits(s))],axis=0)
                                      for s in N]),0,axis)
        w &= safe
        if np.array_equal(w,x):
            break
        x = w
    return frozen,hist

for i,T in [(0,(0,8,9)),(1,(0,0,4)),(2,(0,0,4)),(3,(0,0,4))]:
    status,n,d,roles,cuts,A = solve_case(i,T,53)
    print("omission, root, move, status, order, distinct mobile moves, added response roles, P6 cuts:",
          i,4+i,T,status,n,d,roles,cuts,flush=True)
    if A is not None:
        print("earlier-neighbor masks after the 20-vertex seed:",
              [A[j]&((1<<j)-1) for j in range(B,n)],flush=True)
        print("oriented P6 = 0; unrestricted frozen-pair survival by round (mobile index 0,1,2),"
              " unrestricted three-cop fixed point:",certificate(A,T),flush=True)
```
