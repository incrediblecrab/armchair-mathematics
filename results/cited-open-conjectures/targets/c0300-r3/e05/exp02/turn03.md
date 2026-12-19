```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
from threading import Timer
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

def drawable(chords):
    pages = []
    for i,(a,b) in enumerate(chords):
        pages.append([j for j,(c,d) in enumerate(chords[:i])
                      if a < c < b < d or c < a < d < b])
    adj = [[] for _ in pages]
    for i,js in enumerate(pages):
        for j in js:
            adj[i].append(j)
            adj[j].append(i)
    color = {}
    for i in range(len(adj)):
        if i not in color:
            color[i] = 0
            stack = [i]
            while stack:
                x = stack.pop()
                for y in adj[x]:
                    if y not in color:
                        color[y] = 1-color[x]
                        stack.append(y)
                    elif color[y] == color[x]:
                        return False
    return True

def pathsets(m,r):
    for z in combinations(range(m-r+1),r):
        yield tuple(x+j for j,x in enumerate(z))

def census(m,a,seconds,cap):
    # Residual path 0,...,m-1. Close the Hamiltonian cycle through one intact
    # tight 8-cell. Enumerate chord matchings entirely within the residual
    # path which force alpha <= a and leave at least four residual ports.
    n = m+8
    cell = ((m,m+7),(m+1,m+5),(m+2,m+6))
    edges = [e for e in combinations(range(m),2) if e[1]-e[0] >= 3]
    N = len(edges)
    idof = {e:i+1 for i,e in enumerate(edges)}
    F = []
    for v in range(m):
        inc = [idof[e] for e in edges if v in e]
        F.extend([-i,-j] for i,j in combinations(inc,2))
    for i in range(1,N+1):
        F.extend(([-i,N+i,2*N+i],[-N-i,i],[-2*N-i,i],[-N-i,-2*N-i]))
    for e,f in combinations(edges,2):
        x,y = e
        u,v = f
        if x < u < y < v or u < x < v < y:
            i,j = idof[e],idof[f]
            F.extend(([-N-i,-N-j],[-2*N-i,-2*N-j]))
    for z in pathsets(m,a+1):
        F.append([idof[e] for e in combinations(z,2) if e in idof])
    qmax = (m-4)//2
    F.extend(CardEnc.atmost(list(range(1,N+1)),bound=qmax,top_id=3*N,
                            encoding=EncType.seqcounter).clauses)
    hosts = {}
    complete = False
    labeled = 0
    with Minisat22(bootstrap_with=F) as solver:
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        try:
            while labeled < cap:
                sat = solver.solve_limited(expect_interrupt=True)
                if sat is not True:
                    complete = sat is False
                    break
                pos = set(x for x in solver.get_model() if 1 <= x <= N)
                C = tuple(edges[i-1] for i in sorted(pos))
                occupied = {v for e in C for v in e}
                assert len(occupied) == 2*len(C) and drawable(C+cell)
                block = [-i for i in pos]
                if len(pos) < qmax:
                    block += [i for e,i in idof.items() if not occupied.intersection(e)]
                solver.add_clause(block)
                labeled += 1
                rev = tuple(sorted((m-1-y,m-1-x) for x,y in C))
                K = min(C,rev)
                if K not in hosts:
                    free = sorted(set(range(n))-{v for e in K+cell for v in e})
                    pairs = [e for e in combinations(free,2) if e[1]-e[0] not in (1,n-1)
                             and drawable(K+cell+(e,))]
                    mixed = [(e,f) for e,f in combinations(pairs,2)
                             if not set(e).intersection(f) and drawable(K+cell+(e,f))]
                    hosts[K] = (pairs,mixed)
        finally:
            timer.cancel()
            timer.join()
    print("order",n,"exhausted",complete,"labeled",labeled,"reflection classes seen",
          len(hosts),"host counts by number of jointly drawable disjoint nonedge-pairs:",
          sorted(Counter(len(v[1]) for v in hosts.values()).items()),flush=True)
    return cell,hosts

def exact_test(m,a,cell,hosts,limit):
    n,k = m+8,a+3
    # Use all size-k host sets at order 24, and sizes k,k-1 at order 29.
    # A rational feasible point on this support is sufficient in either case.
    V = sorted(hosts,key=lambda C:(-len(hosts[C][1]),-len(hosts[C][0]),C))[:limit]
    counts = Counter()
    printed = False
    cellsets = []
    for s in range(256):
        if s & (s<<1) or any((s>>(x-m)) & (s>>(y-m)) & 1 for x,y in cell):
            continue
        cellsets.append(s)
    assert max(s.bit_count() for s in cellsets) == 3
    path = {r:[sum(1<<v for v in z) for z in pathsets(m,r)] for r in (a,a-1)}
    for C in V:
        pairs,mixed = hosts[C]
        cm = [(1<<x)|(1<<y) for x,y in C]
        S = []
        for r,ms in path.items():
            for s in ms:
                if any(s & b == b for b in cm):
                    continue
                for t in cellsets:
                    if (s>>(m-1)) & t & 1 or (t>>7) & s & 1:
                        continue
                    if r+t.bit_count() >= k-(n==29):
                        S.append(s|(t<<m))
        assert max(s.bit_count() for s in S) == k
        M = np.array(S,dtype=np.int64)
        A = np.array([np.ones(len(S))]+[(M>>v)&1 for v in range(n)],dtype=np.int8)
        bs = [(1<<x)|(1<<y) for x,y in pairs]
        B = np.array([(M&b)==b for b in bs],dtype=np.int8).reshape((len(bs),len(S)))
        res = linprog(np.zeros(len(S)),A_eq=A,b_eq=[8]+[3]*n,
                      A_ub=np.vstack((-B,B)) if bs else None,
                      b_ub=[-1]*len(bs)+[2]*len(bs) if bs else None,method="highs-ds")
        if not res.success:
            counts["unresolved stronger LP"] += 1
            if counts["unresolved stronger LP"] <= 3:
                print("needs separate configuration LP",n,C,"pairs",pairs,flush=True)
            continue
        J = np.flatnonzero(res.x>0)
        q = [Fraction(float(res.x[j])).limit_denominator(10**8) for j in J]
        D = lcm(*(x.denominator for x in q))
        supp = [(S[j],x.numerator*(D//x.denominator)) for j,x in zip(J,q)]
        assert all(w>0 for s,w in supp) and sum(w for s,w in supp)==8*D
        assert all(sum(w for s,w in supp if s>>v&1)==3*D for v in range(n))
        ts = [sum(w for s,w in supp if s&b==b) for b in bs]
        assert all(D<=t<=2*D for t in ts)
        counts["universal exact"] += 1
        counts["nonadjacent mixed configurations (both assignments)"] += 2*len(mixed)
        if mixed and not printed:
            print("example: residual chords",C,"pairs",pairs,"jointly drawable",mixed[0],
                  "denominator",8*D,"overlap numerators",ts,"support",supp,flush=True)
            printed = True
    print("order",n,"tested",len(V),dict(counts),flush=True)

for m,a,secs,cap in [(16,6,25,2000),(21,8,105,2500)]:
    cell,hosts = census(m,a,secs,cap)
    exact_test(m,a,cell,hosts,80)
```
