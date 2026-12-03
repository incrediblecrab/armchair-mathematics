```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
import sympy as sp
import networkx as nx
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, prod

rng = np.random.default_rng(413992)
R = np.array([[sum(1 << p[i] for i in range(4) if m >> i & 1)
               for m in range(16)] for p in permutations(range(4))], dtype=np.uint16)

def lut(c):
    a = np.zeros(1 << len(c), dtype=np.int64)
    for i, v in enumerate(c):
        k = 1 << i
        a[k:2*k] = a[:k] + v
    return a

def matrix(m, h):
    q = len(m)
    A = np.zeros((q+4, q+4), dtype=np.int64)
    A[:4, :4] = 1 - np.eye(4, dtype=np.int64)
    for j, v in enumerate(m):
        A[4+j, :4] = A[:4, 4+j] = (int(v) >> np.arange(4)) & 1
    for i, (a, b) in enumerate(combinations(range(q), 2)):
        A[4+a, 4+b] = A[4+b, 4+a] = (int(h) >> i) & 1
    return A

def edgecode(A):
    return sum(int(A[i,j]) << k for k, (i,j) in
               enumerate(combinations(range(len(A)), 2)))

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def census(q):
    # Vertices 0..3 form the prescribed K4. A boundary specifies the four
    # anchor incidences of every other vertex. No outsider may see all four.
    E = list(combinations(range(q), 2))
    e = len(E)
    N = 1 << e
    allgraphs = (1 << N)-1
    Q = 1 << q
    edge = []
    for i in range(e):
        k = 1 << i
        edge.append((allgraphs // ((1 << (2*k))-1)) * (((1 << k)-1) << k))
    cq = [allgraphs]*Q
    for S in range(Q):
        for i,(a,b) in enumerate(E):
            if S >> a & S >> b & 1:
                cq[S] &= edge[i]

    layers = [bytearray((N+7)//8) for _ in range(e+1)]
    for h in range(N):
        layers[h.bit_count()][h//8] |= 1 << (h % 8)
    layers = [int.from_bytes(a, "little") for a in layers[::-1]]

    def edge_opt(live):
        # Uniform bags and the all-ones PSD witness: exact maximum edge count.
        for layer in layers:
            z = live & layer
            if z:
                return 1 << (z.bit_length()-1)
        return 0

    P = np.array(list(permutations(range(q))), dtype=int)
    PM = np.zeros((len(P),e), dtype=np.int64)
    for k,(a,b) in enumerate(E):
        for j,p in enumerate(P):
            old = tuple(sorted((int(p[a]), int(p[b]))))
            PM[j,E.index(old)] = 1 << k

    seen, groups, reps = set(), [], defaultdict(list)
    raw = labelled = added = reopt = 0
    base = nx.cycle_graph(9)
    contains_cycle_core = []
    for m in combinations_with_replacement(range(15),q):
        if m in seen:
            continue
        orbit = {tuple(sorted(row)) for row in R[:,list(m)].tolist()}
        seen.update(orbit)
        U = [15]*Q
        live = allgraphs
        for S in range(1,Q):
            bit = S & -S
            U[S] = U[S^bit] & m[bit.bit_length()-1]
            if S.bit_count() + U[S].bit_count() >= 5:
                live &= ~cq[S]
        if not live:
            continue
        opt = edge_opt(live)

        def obstruction(r):
            k = r.bit_count()
            d = [cq[S] if S.bit_count() <= k+1 and
                 S.bit_count()+(U[S]&r).bit_count() > k else 0
                 for S in range(Q)]
            for j in range(q):
                bit = 1 << j
                for S in range(Q):
                    if S & bit:
                        d[S] |= d[S^bit]
            return d

        # Since the anchor is a clique, only colorings splitting it exactly
        # according to its budgets can be feasible. Enforce each disjunction
        # on the whole edge master; reoptimize whenever its optimizer is cut.
        for r in (1,2,4,8,3,5,9):
            red, blue = obstruction(r), obstruction(15^r)
            for S in range(Q):
                new = live & (red[S] | blue[Q-1-S])
                if new != live:
                    added += 1
                    live = new
                    if not (opt & live):
                        reopt += 1
                        opt = edge_opt(live)
                    if not live:
                        break
            if not live:
                break
        if not live:
            continue

        hs = np.array(list(members(live)), dtype=np.int64)
        raw += len(hs)
        labelled += (len(hs)*len(orbit)*factorial(q) //
                     prod(factorial(v) for v in Counter(m).values()))
        for h in hs:
            A = matrix(m,h)
            deg = A.sum(axis=1)
            key = tuple(sorted((int(deg[i]),tuple(sorted(deg[A[i]!=0].tolist())))
                               for i in range(len(A))))
            g = nx.from_numpy_array(A)
            if not any(nx.is_isomorphic(g,g0) for g0 in reps[key]):
                reps[key].append(g)
                gc = nx.complement(g)
                cores = [gc] if q == 5 else [gc.subgraph(set(gc)-{i}) for i in gc]
                contains_cycle_core.append(any(all(d == 2 for _,d in s.degree())
                                               and nx.is_isomorphic(s,base) for s in cores))

        # Factor all labelings: one root permutation and one outsider
        # permutation. For a fixed outsider permutation the optimal root
        # permutation and optimal surviving outsider edge mask are independent.
        boundary = R[:,list(m)][:,P]
        def pack(z):
            return sum(z[:,:,i] << (4*i) for i in range(z.shape[2]))
        head, tail = pack(boundary[:,:,:3]), pack(boundary[:,:,3:])
        bits = (hs[:,None] >> np.arange(e)) & 1
        hm = (PM @ bits.T).astype(np.uint16)
        groups.append((head,tail,hm))
    print("order",q+4,"surviving boundary orbits",len(groups),
          "canonical-boundary completions",raw,"labelled masks with fixed K4",labelled,
          "unrooted isomorphism classes",len(contains_cycle_core),
          "classes containing induced complement(C9)",sum(contains_cycle_core),
          "nonredundant coloring cuts / incumbent reoptimizations",added,reopt,flush=True)
    return groups,[nx.to_numpy_array(g,dtype=np.int64) for gs in reps.values() for g in gs]

def edge_max(groups, C):
    q = len(C)-4
    a = lut(C[:4,4:7].T.ravel())
    b = lut(C[:4,7:].T.ravel())
    z = lut([C[4+i,4+j] for i,j in combinations(range(q),2)])
    best = None
    for head,tail,hm in groups:
        cross = a[head]+b[tail]
        free = z[hm]
        scores = cross.max(axis=0)+free.max(axis=1)
        p = int(np.argmax(scores))
        v = int(scores[p])
        if best is None or v > best:
            best = v
            r = int(np.argmax(cross[:,p]))
            u = int(head[r,p]) | (int(tail[r,p]) << 12)
            m = [(u >> (4*j)) & 15 for j in range(q)]
            winner = m, int(hm[p,np.argmax(free[p])])
    A = matrix(*winner)
    assert int(np.triu(A*C,1).sum()) == best+int(np.triu(C[:4,:4],1).sum())
    return A

def gram(A,b):
    v,V = np.linalg.eigh(A*b[:,None]*b / int(b@b))
    H = np.rint(8192*V*np.sqrt(np.maximum(v,0))).astype(np.int64)
    return H@H.T

def improve_b(A,b,G,cap):
    T = A*G
    for i in rng.permutation(len(b)):
        old = int(b[i])
        num,den = int(b@T@b),int(b@b)
        slope = 2*int(T[i]@b)
        top,bot,win = num,den,old
        for u in range(1,cap+1):
            v,z = num+(u-old)*slope,den+u*u-old*old
            if v*bot > top*z:
                top,bot,win = v,z,u
        b[i] = win

scale = 10**8
def exact(A,b):
    n = int(b@b)
    P = sp.Matrix((A*(b*b)).tolist()).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1,scale**2))
    assert sum(m for _,m in roots) == len(A)
    out = []
    for (a,z),m in roots:
        if z <= 0:
            continue
        assert a >= 0
        out.append((int(sp.floor(a*scale)),int(sp.ceiling(z*scale)),m))
    lo = F(sum(m*a*a for a,_,m in out),scale**2*n*n)
    hi = F(sum(m*z*z for _,z,m in out),scale**2*n*n)
    return lo,hi,out

def ceil(z):
    return -((-z.numerator)//z.denominator)

for q in (5,6):
    groups,reps = census(q)
    t = q+4
    b = np.ones(t,dtype=np.int64)
    uniform = [exact(A,b) for A in reps]
    print("uniform bags, exhaustive maximum s+/n² in units 1e-9:",
          int(10**9*max(x[0] for x in uniform)),
          ceil(10**9*max(x[1] for x in uniform)),flush=True)
    for cap in (3,10):
        states = {}
        def record(A,b):
            k = edgecode(A),tuple(b.tolist())
            if k not in states:
                states[k] = exact(A,b)
            if states[k][1] >= F(9,16):
                print("threshold case",hex(k[0]),(b*b).tolist(),states[k],flush=True)

        for trial in range(5):
            H,T,M = groups[int(rng.integers(len(groups)))]
            rr,pp = int(rng.integers(24)),int(rng.integers(M.shape[0]))
            u = int(H[rr,pp]) | (int(T[rr,pp]) << 12)
            A = matrix([(u >> (4*j)) & 15 for j in range(q)],
                       M[pp,int(rng.integers(M.shape[1]))])
            b = rng.integers(1,cap+1,t,dtype=np.int64)
            if not trial:
                b[:] = 1
            for _ in range(8):
                prev = edgecode(A),tuple(b.tolist())
                record(A,b)
                C = gram(A,b)*b[:,None]*b
                A2 = edge_max(groups,C)
                if int((C*A2).sum()) > int((C*A).sum()):
                    A = A2
                record(A,b)
                improve_b(A,b,gram(A,b),cap)
                if prev == (edgecode(A),tuple(b.tolist())):
                    break
            record(A,b)
        k = max(states,key=lambda k:states[k][0])
        lo,hi,roots = states[k]
        w = [u*u for u in k[1]]
        n = sum(w)
        print("order/cap",t,cap,"states",len(states),
              "max s+/n² in units 1e-9",int(10**9*lo),
              ceil(10**9*max(x[1] for x in states.values())),
              "best lex mask",hex(k[0]),"bags",w,"n",n,
              "positive roots (endpoints / 1e8, multiplicity)",roots,
              "D in units 1e-6",
              int(10**6*n*n*(F(9,16)-hi)),ceil(10**6*n*n*(F(9,16)-lo)),
              flush=True)
```
