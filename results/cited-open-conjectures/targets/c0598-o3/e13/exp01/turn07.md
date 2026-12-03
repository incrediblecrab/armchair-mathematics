```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, m):
    return [a | (((m >> i) & 1) << len(A)) for i, a in enumerate(A)] + [m]

def component(A, r, mask):
    seen = front = mask & (1 << r)
    while front:
        nb = 0
        for v in bits(front):
            nb |= A[v]
        front = nb & mask & ~seen
        seen |= front
    return seen

def paths(maybe, must, new=0, cap=6):
    n = len(maybe)
    def rec(p, avail, used):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        v = p[-1]
        cand = maybe[v] & avail
        if used == cap:
            cand &= ~new
        for w in bits(cand):
            yield from rec(p+(w,), avail & ~must[v] & ~(1 << w),
                           used + ((new >> w) & 1))
    for v in range(n):
        yield from rec((v,), ((1 << n)-1) ^ (1 << v), (new >> v) & 1)

def certify(A):
    n = len(A)
    mask = (1 << n)-1
    N = [a | (1 << i) for i,a in enumerate(A)]
    def dil(m):
        v = 0
        for i in bits(m):
            v |= N[i]
        return v
    K = component(A, 5, mask & ~(N[1] | N[2]))
    L = component(A, 5, K & ~N[3])
    B = K & dil(L) & ~L
    W = [K & ~u for u in N]
    hist = []
    while True:
        hist.append(sum(x.bit_count() for x in W))
        D = list(map(dil,W))
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W == T:
            break
        W = T
    assert W[3] & 32
    print("  guarded",hist,"L",list(bits(L)),"boundary",list(bits(B)))
    for y in bits(B):
        R = N[5] & W[y]
        assert R and not R & ~B
        assert all(N[r] & W[z] for r in bits(R) for z in bits(L))
        print("  3->",y,"fixed replies",list(bits(R)))
    rows = np.array(N,dtype=np.uint64)
    V = np.uint64(mask) & ~(rows[:,None,None] | rows[None,:,None] | rows[None,None,:])
    I = tuple(map(np.array,zip(*combinations_with_replacement(range(n),3))))
    hist = []
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals, inv = np.unique(V,return_inverse=True)
        D = np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(3):
            M = D.swapaxes(0,ax)
            D = np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                          for u in N]).swapaxes(0,ax)
        T = V & D
        if np.array_equal(T,V):
            break
        V = T
    print("  unrestricted triples",hist,"surviving openings",
          np.count_nonzero(V[I]),"/",len(I[0]),flush=True)

def search(core, h):
    b = len(core)
    n = b+h
    mask = (1 << n)-1
    new = mask ^ ((1 << b)-1)
    last = 1
    def var():
        nonlocal last
        last += 1
        return last
    with Solver(name='g4') as s:
        s.add_clause([1])
        def clause(*xs):
            if 1 not in xs:
                s.add_clause([x for x in xs if x != -1])
        E = [[1]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            E[i][j] = E[j][i] = var() if j>=b else (1 if core[i] & (1<<j) else -1)

        # Relabel only new vertices, in decreasing order of their core masks.
        for u in range(b,n-1):
            pref = 1
            for i in reversed(range(b)):
                a, d = E[i][u], E[i][u+1]
                clause(-pref,a,-d)
                q = var()
                clause(-pref,a,d,q)
                clause(-pref,-a,-d,q)
                pref = q

        # A true W[c,r] must be safe and closed under every mobile-cop move.
        # D[d,r] requires one reply made from r in this same graph.
        W = {}
        for c in range(n):
            for r in range(n):
                guards = [E[u][r] for u in (1,2,c)]
                if 1 not in guards:
                    w = W[c,r] = var()
                    for a in guards:
                        clause(-w,-a)
        clause(W[3,5])
        D = {}
        for (c,r),w in W.items():
            for d in range(n):
                if c==d or E[c][d]==-1:
                    continue
                if (d,r) not in D:
                    replies = []
                    for t in range(n):
                        wt = W.get((d,t))
                        if wt is None or E[r][t]==-1:
                            continue
                        if E[r][t]==1:
                            replies.append(wt)
                        else:
                            q = var()
                            clause(-q,wt)
                            clause(-q,E[r][t])
                            replies.append(q)
                    D[d,r] = var()
                    clause(-D[d,r],*replies)
                clause(-w,-E[c][d],D[d,r])

        def blocker(p):
            return tuple(sorted(lit for i,j in combinations(range(6),2)
                                if abs(lit := (-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])) != 1))
        maybe = [sum(1<<j for j in range(n) if i!=j and E[i][j]!=-1) for i in range(n)]
        must = [sum(1<<j for j in range(n) if i!=j and E[i][j]==1) for i in range(n)]
        for xs in {blocker(p) for p in paths(maybe,must,new,2)}:
            clause(*xs)
        tries = 0
        while s.solve():
            tries += 1
            pos = {x for x in s.get_model() if x>0}
            A = [sum(1<<j for j in range(n) if i!=j and E[i][j] in pos) for i in range(n)]
            cc = component(A,0,mask)
            if cc != mask:
                clause(*(E[i][j] for i in bits(cc) for j in bits(mask^cc)))
            p6 = list(paths(A,A))
            for xs in {blocker(p) for p in p6}:
                clause(*xs)
            if not p6 and cc==mask:
                print("order",n,"SAT after",tries,"models; append",
                      [A[i] & ((1<<i)-1) for i in range(b,n)],
                      "edges",sum(x.bit_count() for x in A)//2,"induced P6",len(p6),flush=True)
                certify(A)
                return True
        print("order",n,"UNSAT; refinements",tries,flush=True)
        return False

for name,pins,upper in [('empty',[42,64,164,146,137,0],15),
                        ('even',[42,85,242,489,0],16)]:
    A = [(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
    for m in pins:
        A = add(A,m)
    print(name,"arbitrary connected P6-free induced extensions, no template restrictions",flush=True)
    for n in range(len(A),upper):
        if search(A,n-len(A)):
            break
    else:
        print("minimum guarded-survivor order is the previously certified",upper,flush=True)
```
