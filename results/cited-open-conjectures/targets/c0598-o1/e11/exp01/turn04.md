```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from operator import or_
from time import monotonic
import numpy as np

# Unbounded-order extension test for a marked dominating induced claw.
# If a winning start exists opposite its center, switching the omission to
# each leaf forces three adjacent winning replies private to those leaves.
# Thus vertices 4+i can be chosen winning at D-{i}, with 4 joined to 5,6,7.
# Only the three edges among 5,6,7 remain undetermined in the initial seed.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def union(xs):
    return reduce(or_, xs, 0)

ix5 = list(combinations(range(5), 2))
bad = {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    shape = sum(1<<j for j,t in enumerate(ix5) if t in E)
    mask = sum(1<<i for i in range(5) if (i,5) in E)
    bad.setdefault(shape,set()).add(mask)

def constraints(A,subs):
    for T in subs:
        shape = sum(((A[T[i]]>>T[j])&1)<<k for k,(i,j) in enumerate(ix5))
        if shape in bad:
            m = sum(1<<v for v in T)
            for s in bad[shape]:
                yield m,sum(1<<T[i] for i in bits(s))

def extend_types(A,P,first=False):
    n = len(A)
    if first:
        arr = np.arange(1<<n,dtype=np.int64)
        arr = arr[(arr & 15)!=0]
        subs = combinations(range(n),5)
    else:
        arr = np.concatenate((P,P|(1<<(n-1))))
        subs = (t+(n-1,) for t in combinations(range(n-1),4))
    for m,s in constraints(A,subs):
        arr = arr[(arr&m)!=s]
    return arr

def add_vertex(A,m):
    n = len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def seed(e):
    A = [0]*8
    for i,j in ([(0,i) for i in (1,2,3)] + [(i,4+i) for i in range(4)]
                + [(4,i) for i in (5,6,7)] + list(combinations((5,6,7),2))[:e]):
        A[i] |= 1<<j
        A[j] |= 1<<i
    return tuple(A)

def pathcounts(A):
    V = (1<<len(A))-1
    counts = [0]*6
    def rec(v,d,av):
        counts[d-1] += 1
        t = A[v]&av
        if d==5:
            counts[5] += t.bit_count()
        else:
            for j in bits(t):
                rec(j,d+1,av & ~(A[v]|1<<v))
    for i in range(len(A)):
        rec(i,1,V^(1<<i))
    return counts

def fixed(A):
    n = len(A)
    V = (1<<n)-1
    N = [a|1<<i for i,a in enumerate(A)]
    U = np.uint64
    W = (n+63)//64
    low = (1<<64)-1
    ns = [list(bits(s)) for s in N]
    nb = [np.array([(s>>(64*b))&low for s in N],dtype=U) for b in range(W)]
    safe = [U((V>>(64*b))&low) ^ (z[:,None,None]|z[None,:,None]|z[None,None,:])
            for b,z in enumerate(nb)]
    tri = tuple(np.array([(i,j,k) for k in range(n) for j in range(k+1)
                          for i in range(j+1)]).T)
    hist = []
    x = safe
    while True:
        t = [s[tri] for s in x]
        hist.append((sum(int(z).bit_count() for a in t for z in a),
                     int(np.count_nonzero(reduce(np.bitwise_or,t)))))
        ys = []
        for b in range(W):
            w = np.zeros_like(safe[0])
            for r in range(n):
                np.bitwise_or(w,nb[b][r],out=w,where=(x[r//64]&U(1<<(r%64)))!=0)
            for axis in range(3):
                y = np.moveaxis(w,axis,0)
                w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0)
                                          for t in ns]),0,axis)
            ys.append(w&safe[b])
        if all(np.array_equal(a,b) for a,b in zip(x,ys)):
            return hist
        x = ys

def obstruction(A,P):
    n = len(A)
    V = (1<<n)-1
    N = [a|1<<i for i,a in enumerate(A)]
    best = None
    def consider(T,root,label):
        nonlocal best
        m = sum(1<<t for t in T)
        valid = (P&m)==0
        if root is not None:
            valid &= (P&(1<<root))!=0
        opts = P[valid]
        if best is None or len(opts)<len(best[0]):
            best = opts,label,T,root
        return not len(opts)
    for i in range(4):
        C = tuple(j for j in range(4) if j!=i)
        r = 4+i
        dests = {tuple(sorted(set(t))) for t in product(*(bits(N[c]) for c in C))}
        for T in sorted(dests):
            if N[r] & ~union(N[t] for t in T):
                continue
            if consider(T,r,'no safe reply'):
                return best
    for T in combinations(range(n),3):
        if union(N[t] for t in T)==V and consider(T,None,'dominating triple'):
            return best
    for k in (4,6):
        for T in combinations(range(n),k):
            if union(N[t] for t in T)!=V:
                continue
            m = sum(1<<t for t in T)
            deg = sorted((A[t]&m).bit_count() for t in T)
            if k==4:
                if deg!=[1,2,2,3]:
                    continue
            else:
                if deg!=[2]*6:
                    continue
                x = 1<<T[0]
                for _ in range(3):
                    x |= union(A[t] for t in bits(x))&m
                if x!=m:
                    continue
            if consider(T,None,'dominating paw' if k==4 else 'dominating C6'):
                return best
    return best

def run(e):
    A = seed(e)
    print("leaf-private edge count",e,"seed path counts",pathcounts(A),flush=True)
    if pathcounts(A)[5]:
        return
    stack = [(A,extend_types(A,None,True))]
    end = monotonic()+48
    tally = Counter()
    closed = Counter()
    largest = 0
    while stack and monotonic()<end:
        A,P = stack.pop()
        n = len(A)
        largest = max(largest,n)
        if n>=24:
            tally['unexplored at size cap'] += 1
            continue
        b = obstruction(A,P)
        if b is None:
            # Every safe reply now has a simultaneous rooted-cycle completion:
            # replace EACH vertex by C4, with complete joins precisely on base
            # edges. Moves project to legal base moves, including passes, and
            # the entire safe reply bag lies outside all three guards.
            B = tuple(sum(1<<j for j in range(4*n) if
                          A[i//4]>>(j//4)&1 or i//4==j//4 and (i-j)%4 in (1,3))
                      for i in range(4*n))
            print("simultaneous survivor earlier-neighbor masks",
                  [a&((1<<i)-1) for i,a in enumerate(A)],flush=True)
            print("base paths and unrestricted fixed point",pathcounts(A),fixed(A),flush=True)
            print("C4 completion paths and unrestricted fixed point",pathcounts(B),fixed(B),flush=True)
            return
        opts,label,T,r = b
        if not len(opts):
            closed[label] += 1
            continue
        tally['splits'] += 1
        for m in sorted(map(int,opts),key=lambda t:(t.bit_count(),t),reverse=True):
            Q = add_vertex(A,m)
            stack.append((Q,extend_types(Q,P)))
    print("pending nodes",len(stack),"largest order",largest,
          "branch counts",dict(tally),"certified leaves",dict(closed),flush=True)

for e in range(4):
    run(e)
```
