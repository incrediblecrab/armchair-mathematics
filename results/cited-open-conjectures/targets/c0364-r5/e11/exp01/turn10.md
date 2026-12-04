```python
from collections import Counter
from functools import cache
from itertools import product

# Contract the growing vertices explicitly on the SCC topologies surviving
# the scalar-support frontier. Acyclic SCCs and arrows between SCCs
# contribute no traces. The multiplicities of fixed vertices remain
# symbolic while computing each saturation threshold.
cycle_types = {2:222, 3:190, 4:24}
theta_types = {
    (0,2,2):1308, (0,2,3):1182, (0,3,3):168, (1,1,1):48,
    (1,1,2):324, (1,1,3):126, (1,2,2):648, (1,2,3):276,
    (1,3,3):12, (2,1,1):6, (2,1,2):48, (2,1,3):18,
}
def make(typ):
    if len(typ)==1:
        n, = typ
        edges = [(i,(i+1)%n) for i in range(n)]
        shared = ()
    else:
        h,r,s = typ
        shared = tuple(range(h+1))
        n = h+1
        edges = [(i,i+1) for i in range(h)]
        for length in (r,s):
            path = [h,*range(n,n+length-1),0]
            n += length-1
            edges.extend(zip(path,path[1:]))
    E = [[0]*n for _ in range(n)]
    for i,j in edges:
        E[i][j] += 1
    return tuple(map(tuple,E)),shared

def eliminate(A,i):
    assert A[i][i]==0
    keep = [j for j in range(len(A)) if j!=i]
    return tuple(tuple(A[j][k]+A[j][i]*A[i][k] for k in keep) for j in keep)

def saturate(A,G):
    ids = list(range(len(A)))
    fixed = [i for i in ids if i not in G]
    bounds = []
    left = set(G)
    while left:
        for i,v in enumerate(ids):
            if v in left and not any(A[j][i] for j,w in enumerate(ids) if w in left):
                break
        else:
            return None
        bounds.append(tuple(A[ids.index(w)][i] for w in fixed))
        A = eliminate(A,i)
        ids.pop(i)
        left.remove(v)
    assert ids==fixed and ids
    return A,tuple(bounds)

@cache
def dim(A,m):
    # Strong support with positive multiplicities; elimination preserves
    # strong connectivity. Only the single-loop quiver is exceptional
    # in the strong Euler-inequality criterion for a simple representation.
    n = len(m)
    if n==1:
        loops = A[0][0]
        return m[0] if loops==1 else (1+(loops-1)*m[0]**2 if loops else 0)
    for i,d in enumerate(m):
        incoming = sum(A[j][i]*m[j] for j in range(n))
        outgoing = sum(A[i][j]*m[j] for j in range(n))
        if not A[i][i] and min(incoming,outgoing)<=d:
            return dim(eliminate(A,i),m[:i]+m[i+1:])
    assert sum(map(sum,A))>n
    assert all(min(sum(A[j][i]*m[j] for j in range(n)),
                   sum(A[i][j]*m[j] for j in range(n)))>=m[i] for i in range(n))
    return 1-sum(d*d for d in m)+sum(x*m[i]*m[j] for i,row in enumerate(A)
                                       for j,x in enumerate(row))

types = {(s,):v for s,v in cycle_types.items()} | theta_types
marks = Counter()
stopping = Counter()
weighted = Counter()
maxT = maxR = 0
for typ,multiplicity in sorted(types.items()):
    A,shared = make(typ)
    n = len(A)
    for mask in range(1<<n):
        G = {i for i in range(n) if mask>>i & 1}
        sat = saturate(A,G)
        if sat is None:
            continue
        H,bounds = sat
        fixed = [i for i in range(n) if i not in G]
        R = max(map(sum,bounds),default=0)
        # For arbitrary fixed multiplicities, T = R * max fixed dimension
        # suffices even with no seed copies on the growing vertices.
        marks[len(typ),R] += 1
        maxR = max(maxR,R)
        for f in product((1,2,3),repeat=len(fixed)):
            D = dict(zip(fixed,f))
            T = max((sum(x*y for x,y in zip(row,f)) for row in bounds),default=0)
            maxT = max(maxT,T)
            def finite(t):
                return dim(A,tuple(D.get(i,t) for i in range(n)))
            actual = dim(H,f)
            assert finite(max(1,T))==actual
            # Fixed dimensions larger than 3 need no new obstruction
            # class: on a cycle use its minimum, on a theta test whether
            # any shared vertex has dimension 1. Growing entries equal
            # to t model the slowest ray; adding seed copies or increasing
            # their growth cannot delay the first obstruction.
            if not shared:
                predicted = min(f)
            else:
                predicted = 2 if any(D.get(i,2)==1 for i in shared) else 3
            target = min(actual,3)
            assert target==predicted
            seq = tuple(min(3,finite(t)) for t in (1,2,3))
            assert seq==tuple(sorted(seq)) and seq[-1]==target
            first = seq.index(target)+1
            stopping[target,first] += 1
            weighted[target,first] += multiplicity
print("Single-SCC topologies:",len(types),"labelled supports:",sum(types.values()))
print("Acyclic growing markings by (1=cycle/3=theta, max incoming coefficient sum):",
      sorted(marks.items()))
print("Largest symbolic incoming coefficient sum:",maxR,
      "; largest sufficient contraction T with fixed dimensions through 3:",maxT)
print("Slowest growing multiplicities; (stabilized dimension capped at 3,"
      " first positive t attaining it), representative counts:",sorted(stopping.items()))
print("Same, counting labelled SCC supports:",sorted(weighted.items()))
```
