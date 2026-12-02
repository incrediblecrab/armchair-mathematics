```python
from collections import Counter
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def canon_A(k):
    # Low-left size c=k+2. Its first k vertices have the low-low matching.
    # Record, for each high-right column, which low rows omit it.
    c = k+2
    P = {(0,)*c}
    for i in range(c):
        nxt = set()
        for p in P:
            for J in combinations(range(c), 2 if i < k else 1):
                q = list(p)
                for j in J:
                    q[j] |= 1 << i
                nxt.add(tuple(sorted(q)))
        P = nxt
    # Matched row permutations can also be applied to the paired low
    # columns. Their wiring is enumerated afterwards with all labels fixed.
    maps = []
    for p in permutations(range(k)):
        for t in ((k,k+1),(k+1,k)):
            z = p+t
            maps.append([sum(1 << z[i] for i in bits(x)) for x in range(1 << c)])
    reps = set()
    for a in P:
        if min(a) and max(x.bit_count() for x in a) <= k+1:
            reps.add(min(tuple(sorted(f[x] for x in a)) for f in maps))
    return sorted(reps)

def canon_B(k):
    # First k symbols: high row omitted by each matched low column.
    # Last symbol: distinguished high row of total degree k+3.
    words = [()]
    for _ in range(k+1):
        words = [w+(x,) for w in words for x in range(max(w,default=-1)+2)]
    return words

def has_perfect(rows):
    for u in range(1,1 << len(rows)):
        v = 0
        for i in bits(u):
            v |= rows[i]
        if v.bit_count() < u.bit_count():
            return False
    return True

def exact_degree(solver, xs, d):
    for s in combinations(xs,d+1):
        solver.add_clause([-x for x in s])
    for s in combinations(xs,len(xs)-d+1):
        solver.add_clause(list(s))

def direct(rows,k):
    n = len(rows)
    high = [sum(r >> j & 1 for r in rows) > k+1 for j in range(n)]
    owner = [-1]*n
    def aug(i,seen):
        for j in bits(rows[i]):
            if j in seen or not (rows[i].bit_count()>k+1 or high[j]):
                continue
            seen.add(j)
            if owner[j]<0 or aug(owner[j],seen):
                owner[j]=i
                return True
        return False
    assert all(aug(i,set()) for i in range(n))
    D = [sum(1<<owner[j] for j in bits(r) if owner[j]!=i) for i,r in enumerate(rows)]
    pairs = [(r.bit_count(),sum(q>>i&1 for q in D)) for i,r in enumerate(D)]
    assert (k,k) not in pairs
    cuts = [sum(1<<v for v in s) for t in range(k) for s in combinations(range(n),t)]
    full = (1<<n)-1
    def reach(i,S):
        R = 1<<i
        while True:
            W = R
            for v in bits(R):
                W |= D[v] & ~S
            if W==R:
                return R
            R=W
    for S in cuts:
        assert all(reach(i,S)==full^S for i in bits(full^S))
    cert=[]
    for i,r in enumerate(D):
        for j in bits(r):
            D[i] ^= 1<<j
            S=next(S for S in cuts if not S&((1<<i)|(1<<j)) and not reach(i,S)&(1<<j))
            cert.append((i,j,S))
            D[i]=r
    print("CERTIFIED k,G rows,right-to-left matching,D rows,(out,in),cut count,arc witnesses:",
          k,rows,owner,D,pairs,len(cuts),cert,flush=True)

def run(k):
    # At n=2m+1, m=k+1, test the case of m+1 low lefts and m low
    # rights (also covers its transpose). Then all matching edges are
    # mixed, low-low edges form a k-matching, and h=n-1. For k>=3
    # the only other possible low counts (m,m) are excluded by counting.
    m=k+1
    r,c=m,m+1
    n=r+c
    LL=(1<<k)-1
    fa,fb=(1<<c)-1,(1<<r)-1
    H=n-1
    AS,BS=canon_A(k),canon_B(k)
    parents=[[x^(1<<i) for i in bits(x)] for x in range(1<<n)]
    geom=[]
    for s in range(1<<n):
        I,J=s&fb,s>>r
        if I and J:
            ids=[1+i*c+j for i in bits(I) for j in bits(J)]
            geom.append((s,I,J,I.bit_count()+J.bit_count(),ids))
    stats=Counter()
    start=monotonic()
    print("start k,n,A representatives,B marked words:",k,n,len(AS),len(BS),flush=True)
    for a in AS:
        cd=[x.bit_count() for x in a]
        if not has_perfect([fa^x for x in a]):
            stats["A lacking mixed matching"]+=1
            continue
        X=[fa]*(1<<c)
        for J in range(1,1<<c):
            v=J&-J
            X[J]=X[J^v]&a[v.bit_length()-1]
        lowrows=[(1<<i if i<k else 0) |
                 (sum(1<<j for j in range(c) if not a[j]>>i&1)<<r) for i in range(c)]
        for b in BS:
            rd=[1+b.count(i) for i in range(r)]
            assert sum(rd)==sum(cd)==H
            Y=[fb]*(1<<r)
            bases=[fb ^ sum(1<<j for j in range(k) if b[j]==i) for i in range(r)]
            if max(rd)>c or not has_perfect(bases):
                stats["B infeasible"]+=1
                continue
            for I in range(1,1<<r):
                v=I&-I
                Y[I]=Y[I^v] & ~bases[v.bit_length()-1]
            # Expansion is hitting every empty rectangle of side sum n-k+1.
            # First exclude rectangles with no high row or no high column,
            # by checking expansion restricted to each low color class.
            lowcols=[(1<<j if j<k else 0) |
                     (sum(1<<i for i in range(r) if bases[i]>>j&1)<<c) for j in range(r)]
            ok=True
            for side in (lowrows,lowcols):
                ns=[0]*(1<<len(side))
                for u in range(1,len(ns)):
                    v=u&-u
                    ns[u]=ns[u^v]|side[v.bit_length()-1]
                    if ns[u].bit_count()<u.bit_count()+k:
                        ok=False
                        break
                if not ok:
                    break
            if not ok:
                stats["low expansion failed"]+=1
                continue

            # For fixed nonempty high subsets I,J, the free low sets are
            # X[J],Y[I]. Maximum total low vertices = both sizes minus
            # the number of conflicting pairs of the low-low matching.
            # Keep only inclusion-minimal projected rectangles I x J.
            down=bytearray(1<<n)
            rect=[]
            for s,I,J,z,ids in geom:
                if any(down[p] for p in parents[s]):
                    down[s]=1
                    continue
                x,y=X[J],Y[I]
                if z+x.bit_count()+y.bit_count()-(x&y&LL).bit_count()>=n-k+1:
                    down[s]=1
                    rect.append((I,J,ids))

            with Solver(name="g3") as sol:
                for i,d in enumerate(rd):
                    exact_degree(sol,[1+i*c+j for j in range(c)],d)
                for j,d in enumerate(cd):
                    exact_degree(sol,[1+i*c+j for i in range(r)],d)
                covers=[[] for _ in range(r*c+1)]
                for t,(I,J,ids) in enumerate(rect):
                    sol.add_clause(ids)
                    ri=[rd[i] for i in bits(I)]
                    cj=[cd[j] for j in bits(J)]
                    lb=max(sum(ri)+sum(cj)-H,
                           sum(max(0,d-c+len(cj)) for d in ri),
                           sum(max(0,d-r+len(ri)) for d in cj))
                    if lb>=2:
                        continue
                    # If private, this rectangle may certify its one edge.
                    private=1+r*c+t
                    for e,f in combinations(ids,2):
                        sol.add_clause([-private,-e,-f])
                    for e in ids:
                        covers[e].append(private)
                for e in range(1,r*c+1):
                    sol.add_clause([-e]+covers[e])
                if sol.solve():
                    model=set(sol.get_model())
                    highrows=[bases[i] | (sum(1<<j for j in range(c)
                                               if 1+i*c+j in model)<<r) for i in range(r)]
                    direct(lowrows+highrows,k)
                    return True
                stats["UNSAT wirings"]+=1
    print("finished k,n,counts,seconds:",k,n,dict(stats),round(monotonic()-start,2),flush=True)
    return False

for k in (2,3,4):
    if run(k):
        break
```
