```python
from itertools import combinations, combinations_with_replacement, islice
from collections import Counter, defaultdict
from math import gcd
from time import monotonic
import base64, zlib
import numpy as np
from pysat.solvers import Minisat22

# A symmetry slice of the same bounded-order SAT problem, not an edit
# neighborhood: allow ANY circulant graph at each order. Translation pins
# the single guard to 0, but not the labels of its induced P5 witness.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(A,S,k,starts):
    def ext(p,avail):
        if len(p)==k:
            yield p
            return
        v = p[-1]
        for u in bits(avail&A[v]):
            yield from ext(p+(u,),avail&~A[v]&~(1<<u))
    for u in starts:
        yield from ext((u,),S&~(1<<u))

def chordal(A,S):
    while S:
        for u in bits(S):
            N = S&A[u]
            if all(N&~(A[v]|(1<<v))==0 for v in bits(N)):
                S ^= 1<<u
                break
        else:
            return False
    return True

def game(A,k):
    n = len(A)
    full = (1<<n)-1
    D = [a|(1<<i) for i,a in enumerate(A)]
    nb = [list(bits(d)) for d in D]
    E = np.full((n,)*k,full,dtype=np.uint64)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        E &= np.array([full^d for d in D],dtype=np.uint64).reshape(dims)
    ix = tuple(np.asarray(z) for z in zip(*combinations_with_replacement(range(n),k)))
    h = []
    while True:
        canonical = E[ix]
        h.append(sum(int(m).bit_count() for m in canonical))
        R = np.zeros_like(E)
        for u,d in enumerate(D):
            R |= np.where(E & np.uint64(1<<u),np.uint64(d),np.uint64(0))
        for i in range(k):
            T = np.moveaxis(R,i,0)
            U = np.empty_like(T)
            for u,ns in enumerate(nb):
                U[u] = np.bitwise_and.reduce(T[ns],axis=0)
            R = np.moveaxis(U,0,i)
        F = E&R
        if np.array_equal(E,F):
            return canonical,tuple(h)
        E = F

def search(n,tmax):
    t0 = monotonic()
    V = range(n)
    q = n//2
    ALL = (1<<q)-1
    full = (1<<n)-1
    def dist(a,b):
        x = (a-b)%n
        return min(x,n-x)-1
    dirs = [(1<<i)|(1<<(n-i)) for i in range(1,q+1)]
    def rows(m):
        a = 0
        for i in bits(m):
            a |= dirs[i]
        return [((a<<u)|(a>>(n-u)))&full for u in V]
    units = sorted({tuple(dist(0,u*d) for d in range(1,q+1))
                    for u in range(1,n) if gcd(u,n)==1})
    def image(m,p):
        return sum(1<<p[i] for i in bits(m))
    def possible(on,off,gs,cyc):
        # Overestimate witnesses of a partial assignment: unknown distance
        # classes may be chosen differently for different pairs. A negative
        # answer therefore gives a sound clause on only the fixed classes.
        A = rows(on)
        B = rows(off)
        pos = [full&~(b|(1<<i)) for i,b in enumerate(B)]
        neg = [full&~(a|(1<<i)) for i,a in enumerate(A)]
        S = full
        for g in gs:
            S &= neg[g]
        budget = 1200
        def dfs(slots,i,L):
            nonlocal budget
            if not slots or budget<=0:
                return True
            budget -= 1
            for u in bits(slots[0]):
                nxt = []
                for j,T in enumerate(slots[1:],i+1):
                    edge = j==i+1 or (cyc and i==0 and j==L-1)
                    t = T & (pos if edge else neg)[u]
                    if cyc and i==0:
                        t &= - (1<<(u+1))
                    if not t:
                        break
                    nxt.append(t)
                else:
                    if dfs(nxt,i+1,L):
                        return True
            return False
        return any(dfs([S]*L,0,L) for L in ((4,5,6) if cyc else (5,)))

    stats = Counter()
    wins = Counter()
    example = None
    status = "TIMEOUT"
    with Minisat22() as sat:
        sat.add_clause(list(range(1,q+1)))
        clauses = set()
        def block(on,off):
            assert not (on&off)
            for u in units:
                a,b = image(on,u),image(off,u)
                if (a,b) not in clauses:
                    sat.add_clause([-(j+1) for j in bits(a)]+[j+1 for j in bits(b)])
                    clauses.add((a,b))
        while monotonic()<tmax:
            sat.conf_budget(3000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                status = "EXHAUSTED"
                break
            M = sat.get_model()
            m = sum(1<<i for i in range(q) if M[i]>0)
            A = rows(m)
            D = [a|(1<<u) for u,a in enumerate(A)]
            r = gcd(n,*(i+1 for i in bits(m)))
            if r>1:
                block(0,sum(1<<i for i in range(q) if (i+1)%r))
                stats["disconnect"] += 1
                continue
            g = next(((0,v,w) for v,w in combinations(range(1,n),2)
                      if (D[0]|D[v]|D[w])==full),None)
            if g is not None:
                on = m
                rowsG = [D[v] for v in g]
                for i in bits(m):
                    nd = [d&~(((dirs[i]<<v)|(dirs[i]>>(n-v)))&full)
                          for v,d in zip(g,rowsG)]
                    if nd[0]|nd[1]|nd[2]==full:
                        on ^= 1<<i
                        rowsG = nd
                block(on,0)
                stats["dominating_triple"] += 1
                continue
            bad = list(islice(paths(A,full,6,(0,)),16))
            if bad:
                cuts = set()
                for p in bad:
                    on = off = 0
                    for i,j in combinations(range(6),2):
                        if j==i+1:
                            on |= 1<<dist(p[i],p[j])
                        else:
                            off |= 1<<dist(p[i],p[j])
                    cuts.add((on,off))
                for a,b in cuts:
                    block(a,b)
                stats["induced_P6"] += 1
                continue
            s = full&~D[0]
            p5 = next(paths(A,s,5,bits(s)),None)
            g = (0,) if p5 is None else next(((0,u) for _,u in sorted(
                ((full&~(D[0]|D[u])).bit_count(),u) for u in range(1,q+1))
                if chordal(A,full&~(D[0]|D[u]))),None)
            if g is not None:
                on,off = m,ALL^m
                for i in range(q):
                    a,b = on&~(1<<i),off&~(1<<i)
                    if not possible(a,b,g,len(g)==2):
                        on,off = a,b
                block(on,off)
                stats["no_hole" if len(g)==2 else "no_P5"] += 1
                continue
            E,h = game(A,3)
            if np.all(E!=0):
                print("COUNTEREXAMPLE","n",n,"cyclic_distances",[i+1 for i in bits(m)],
                      "adjacency",[list(bits(a)) for a in A],"induced_P6",0,
                      "3cop_rounds",h,"all_openings",len(E),"min_starts",
                      min(int(x).bit_count() for x in E),"closed_masks_uint64le_sorted_triples_zlib_b85",
                      base64.b85encode(zlib.compress(E.astype("<u8").tobytes())).decode(),flush=True)
                return True,status
            E2,h2 = game(A,2)
            k = 3 if np.all(E2!=0) else 2
            weight = len({image(m,u) for u in units})
            wins["exactly_three" if k==3 else "at_most_two"] += weight
            stats["surviving_multiplier_orbits"] += 1
            if example is None or (k,len(h))>example[0]:
                example = ((k,len(h)),[i+1 for i in bits(m)],p5,h2,h)
            block(m,ALL^m)
    print("CIRCULANT",n,status,"distance_variables",q,"separation_models",dict(stats),
          "distinct_surviving_distance_sets",dict(wins),"learned_clauses",len(clauses),
          "example_(score,distances,P5_outside_N0,2cop,3cop)",example,
          "seconds",round(monotonic()-t0,2),flush=True)
    return False,status

end = monotonic()+250
finished = []
incomplete = []
for n in range(19,61):
    remaining = end-monotonic()
    if remaining<=0:
        break
    won,status = search(n,monotonic()+min(remaining,12))
    (finished if status=="EXHAUSTED" else incomplete).append(n)
    if won:
        break
print("exhausted_circulant_orders",finished,"timed_out_circulant_orders",incomplete,
      "no_claim_about_other_graphs_at_exhausted_orders")
```
