```python
from functools import lru_cache
from math import gcd
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard

def no_double_bound(N):
    # If O > 3N/8, any even Schur triple gives a cube by intersecting
    # four translates of the odds. Then the multiples of 4 are sum-free
    # (at most N/8), and the odd diagonal cubes give O + |L1| <= N/2.
    # Otherwise compute the layer-count bound with no even x,2x.
    sizes = [N >> (i+1) for i in range(1, N.bit_length()-1)]
    @lru_cache(None)
    def tail(i, cap):
        if i == len(sizes):
            return 0
        return max(j + tail(i+1, (sizes[i]-j)//2)
                   for j in range(min(cap, sizes[i])+1))
    return max(5*N//8, max(o + tail(0, N//2-o) for o in range(3*N//8+1)))

def search(H, D, N, even_max, seconds):
    start = monotonic()
    L = N//H
    W = 5*N//8 + 1
    assert no_double_bound(N) == W-1
    def cell(i):
        b,u = divmod(i % N,L)
        return b*min(D,L) + u%D
    C = [cell(i) for i in range(N)]
    rep = {}
    for i,c in enumerate(C):
        rep.setdefault(c, i+1)
    V = [rep[c] for c in C]
    odds = list(range(2,N+1,2))
    min_o = W-even_max
    steps = {}
    for x in range(2,N,2):
        g = gcd(x,N)
        # Odd cosets of <x> must avoid cyclic 111 if x,2x are in A.
        if (g//2)*((2*(N//g))//3) < min_o:
            continue
        if len(rep)==N and x!=g:  # multiplication by an odd unit
            continue
        key = tuple(sorted({V[x],V[2*x%N]}))
        steps.setdefault(key,x)
    edges = set()
    def edge(x,y,z):
        return tuple(sorted({V[x],V[y],V[z],V[(x+y)%N],V[(x+z)%N],
                             V[(y+z)%N],V[(x+y+z)%N]}))
    for x in range(N):
        for y in range(N):
            edges.add(edge(x,x,y))
            edges.add(edge(x,(3*x)%N,y))
    with Minicard() as s:
        for i,v in enumerate(V,1):
            if i!=v:
                s.add_clause([-i,v])
                s.add_clause([i,-v])
        for e in sorted(edges,key=lambda e:(len(e),e)):
            s.add_clause([-v for v in e])
        s.add_atmost([-i for i in range(1,N+1)],N-W)
        s.add_atmost(list(range(1,N+1,2)),even_max)
        s.add_atmost([-i for i in odds],N//2-min_o)
        s.add_atmost(odds,N//3)  # also follows from the required even step
        p = L%D
        if 0<p<L:
            heavy = [v for c,v in rep.items() if c%D<p]
            if len(heavy) in (32,64):
                # The prefix band lifts in these orders (turn 1).
                # Do not use the 64-bound before this run has established it.
                s.add_atmost(heavy,5*len(heavy)//8)
        done = lazy = 0
        pending = []
        steps = list(steps.items())
        for j,(assume,x) in enumerate(steps):
            budget = min(9., (seconds-(monotonic()-start))/max(1,len(steps)-j))
            if budget <= 0.02:
                pending.extend(y for _,y in steps[j:])
                break
            end = monotonic()+budget
            while monotonic()<end:
                timer = Timer(max(0.01,end-monotonic()),s.interrupt)
                timer.start()
                try:
                    result = s.solve_limited(assumptions=list(assume),expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    s.clear_interrupt()
                if result is False:
                    done+=1
                    break
                if result is None:
                    pending.append(x)
                    break
                A = {v-1 for v in s.get_model() if 1<=v<=N}
                assert len(A)>=W and x in A and 2*x%N in A
                bad = set()
                for a in sorted(A):
                    for b in sorted(t for t in A if t>=a and (a+t)%N in A):
                        for c in A:
                            if c>=b and (a+c)%N in A and (b+c)%N in A and (a+b+c)%N in A:
                                bad.add(edge(a,b,c))
                        if len(bad)>=400:
                            break
                    if len(bad)>=400:
                        break
                if not bad:
                    print("COUNTEREXAMPLE",H,D,N,"size",len(A),"cube triples",0,
                          "cells",sorted({C[i] for i in A}),"A",sorted(A),flush=True)
                    return "SAT"
                assert not bad & edges
                for e in sorted(bad):
                    s.add_clause([-v for v in e])
                edges.update(bad)
                lazy+=len(bad)
            else:
                pending.append(x)
        assert done+len(pending)==len(steps)
        print("H,D,N",H,D,N,"threshold",W,"even upper",even_max,
              "no-double upper",no_double_bound(N),"cells",len(rep),
              "step branches UNSAT",done,"of",len(steps),"pending",pending,
              "lazy clauses",lazy,"seconds",round(monotonic()-start,2),flush=True)
        return "UNKNOWN" if pending else "UNSAT"

ref = search(1,64,64,20,45)
if ref=="UNSAT":
    for H,D in ((4,24),(1,96)):
        r = search(H,D,128,40,47)
        if r=="UNSAT":
            # Halving the even subgroup gives the same H and period D/2;
            # every such mask is also a period-D mask at the smaller order.
            search(H,D,256,80,62)
```
