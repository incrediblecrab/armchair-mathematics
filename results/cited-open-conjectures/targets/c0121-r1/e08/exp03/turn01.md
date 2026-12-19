```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from operator import add, sub
from random import Random
import numpy as np
from sympy import zeros

T = ((1,10),(1,9),(2,9),(2,8),(3,8),(3,7),(4,7),(4,6))
n, N = len(T), len(T) + 3
zero = (0,) * n
edge = lambda a,b: (min(a,b), max(a,b))
boundary = {edge(i,(i+1)%N) for i in range(N)}
sides = boundary | set(T)
unit = [tuple(int(i == j) for j in range(n)) for i in range(n)]

def crosses(d,e):
    a,b = d
    u,v = e
    return a < u < b < v or u < a < v < b

def mul(P,Q):
    R = Counter()
    for a,c in P.items():
        for b,d in Q.items():
            R[tuple(map(add,a,b))] += c*d
    return R

@cache
def ptolemy(d):
    if d in boundary:
        return {zero:1}
    if d in T:
        return {unit[T.index(d)]:1}
    a,b = d
    u,v = next((u,v) for u,v in T if crosses(d,(u,v))
               and edge(a,u) in sides and edge(a,v) in sides)
    P = mul(ptolemy(edge(a,u)), ptolemy(edge(b,v)))
    P.update(mul(ptolemy(edge(a,v)), ptolemy(edge(b,u))))
    den = unit[T.index((u,v))]
    return {tuple(map(sub,e,den)):c for e,c in P.items()}

B = zeros(n)
for a,b,c in combinations(range(N),3):
    tri = ((a,b),(b,c),(a,c))
    if all(e in sides for e in tri):
        for e,f in zip(tri,tri[1:]+tri[:1]):
            if e in T and f in T:
                i,j = T.index(e),T.index(f)
                B[i,j] += 1
                B[j,i] -= 1
assert B.det() == 1

def sparse(A):
    return [[(j,int(A[i,j])) for j in range(n) if A[i,j]] for i in range(n)]

def mv(A,x):
    return tuple(sum(v*x[j] for j,v in row) for row in A)

F, I = sparse(B), sparse(B.inv())
active, asc, shift, choices = {}, {}, {}, {}
for d in combinations(range(N),2):
    if d in boundary:
        continue
    P = ptolemy(d)
    assert set(P.values()) == {1}, (d,P)
    raw = [mv(I,e) for e in P]
    low = tuple(map(min,zip(*raw)))
    H = {tuple(map(sub,r,low)) for r in raw}
    shift[d] = mv(F,low)
    J = tuple(i for i,e in enumerate(T) if crosses(d,e))
    active[d] = set(J)
    assert not J or J == tuple(range(J[0],J[-1]+1))
    for k in J[:-1]:
        pairs = {(h[k],h[k+1]) for h in H}
        assert pairs in ({(0,0),(0,1),(1,1)}, {(0,0),(1,0),(1,1)})
        asc[d,k] = (0,1) in pairs
    predicted = set()
    for bits in product(range(2),repeat=len(J)):
        h = [0]*n
        for k,t in zip(J,bits):
            h[k] = t
        if all((h[k] <= h[k+1] if asc[d,k] else h[k] >= h[k+1]) for k in J[:-1]):
            predicted.add(tuple(h))
    assert H == predicted and {tuple(map(add,shift[d],mv(F,h))) for h in H} == set(P)
    choices[d] = sorted(H)
print("A8 zigzag:",T,"det(B)=1; exact Ptolemy/height agreement:",
      len(choices),"diagonals,",sum(map(len,choices.values())),"Laurent terms",flush=True)

def experiment(arcs, powers, exhaustive=False):
    print("M =",list(zip(arcs,powers)),flush=True)
    g = tuple(sum(m*shift[d][i] for d,m in zip(arcs,powers)) for i in range(n))
    cap = [sum(m for d,m in zip(arcs,powers) if i in active[d]) for i in range(n)]
    states = []
    for i in range(n):
        S = defaultdict(list)
        for t in product(*(range(m+1) if i in active[d] else (0,)
                           for d,m in zip(arcs,powers))):
            S[sum(t)].append(t)
        states.append({k:np.array(v,dtype=np.intp) for k,v in S.items()})

    # Given the previous subset of s labeled copies, count possible next subsets of size t.
    def weight(i,d,m,s,t):
        if i+1 not in active[d]:
            return 1
        if i not in active[d]:
            return comb(m,t)
        if asc[d,i]:
            return comb(m-s,t-s) if t >= s else 0
        return comb(s,t) if s >= t else 0

    kernels = [[np.array([[weight(i,d,m,s,t) for t in range(m+1)]
                           for s in range(m+1)],dtype=object)
                for d,m in zip(arcs,powers)] for i in range(n-1)]
    first = {k:np.array([prod(comb(m,int(s)) for m,s in zip(powers,t)) for t in S],
                         dtype=object) for k,S in states[0].items()}

    @lru_cache(maxsize=256)
    def transfer(i,k,l):
        U,V = states[i][k],states[i+1][l]
        W = np.ones((len(U),len(V)),dtype=object)
        for a,K in enumerate(kernels[i]):
            W *= K[U[:,a,None],V[None,:,a]]
        return W

    @lru_cache(maxsize=16000)
    def coefficient(h):
        if any(not 0 <= t <= c for t,c in zip(h,cap)):
            return 0
        v = first[h[0]]
        for i in range(n-1):
            v = v @ transfer(i,h[i],h[i+1])
        return int(sum(v))

    stats = Counter()
    best = [None,None]

    def inspect(j,off,row):
        lo,hi = min(row),max(row)
        seq = tuple(row.get(q,0) for q in range(lo,hi+1))
        cert = (j+1,off,lo,seq)
        if not all(seq):
            raise AssertionError(("INTERNAL ZERO: direction, other exponents, start, full row",cert))
        stats["rows"] += 1
        stats["longest"] = max(stats["longest"],len(seq))
        for t in range(1,len(seq)-1):
            l,c,r = seq[t-1:t+2]
            if c*c < l*r:
                raise AssertionError(("LC FAILURE",cert,"at q",lo+t))
            ratio = Fraction(c*c,l*r)
            deep = min(t,len(seq)-1-t) >= 2
            stats["interior positions"] += 1
            stats["depth >= 2"] += int(deep)
            for k in range(1+int(deep)):
                if best[k] is None or ratio < best[k][0]:
                    best[k] = (ratio,lo+t,cert)

    if exhaustive:
        P = {zero:1}
        for d,m in zip(arcs,powers):
            for _ in range(m):
                P = mul(P,ptolemy(d))
        for e,c in P.items():
            assert coefficient(mv(I,tuple(map(sub,e,g)))) == c
        print("Independent direct Ptolemy product:",len(P),"terms; coefficient sum",sum(P.values()))
        for j in range(n):
            rows = defaultdict(dict)
            for e,c in P.items():
                rows[e[:j]+e[j+1:]][e[j]] = c
            for off,row in rows.items():
                inspect(j,off,row)
    else:
        rng = Random(7241)
        seen = set()
        for _ in range(20):
            h = tuple(map(sum,zip(*(rng.choice(choices[d]) for d,m in zip(arcs,powers)
                                    for _ in range(m)))))
            e = tuple(map(add,g,mv(F,h)))
            for j in range(n):
                off = e[:j]+e[j+1:]
                if (j,off) in seen:
                    continue
                seen.add((j,off))
                v = mv(I,unit[j])
                # Some |v_i| >= 1, so no support is possible outside this displacement range.
                row = {}
                for t in range(-max(cap),max(cap)+1):
                    h1 = tuple(a+t*b for a,b in zip(h,v))
                    c = coefficient(h1)
                    if c:
                        row[e[j]+t] = c
                assert e[j] in row
                inspect(j,off,row)
    print("Exhaustive" if exhaustive else "Sampled full rows",dict(stats))
    for label,result in zip(("all interiors","depth >= 2"),best):
        if result is not None:
            ratio,q,cert = result
            print(label,"min ratio",str(ratio),"at q",q,
                  "; (1-based direction, other exponents, first q, full row) =",cert)
    print(flush=True)

A = ((0,3),(0,4),(0,5))
C = ((0,5),(1,5),(1,4),(5,8))
assert all(not crosses(a,b) for family in (A,C) for a,b in combinations(family,2))
experiment(A,(2,1,1),True)
experiment(A,(5,7,9))
experiment(A,(8,10,12))
experiment(C,(4,3,6,5))
```
