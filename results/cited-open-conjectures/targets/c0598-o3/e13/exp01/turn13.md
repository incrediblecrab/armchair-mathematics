```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def component(A,r,M):
    S = F = M & (1<<r)
    while F:
        nb = 0
        for v in bits(F):
            nb |= A[v]
        F = nb & M & ~S
        S |= F
    return S

def count6(A):
    def dfs(v,M,k):
        moves = A[v]&M
        if k==1:
            return moves.bit_count()
        return sum(dfs(w,M&~A[v]&~(1<<w),k-1) for w in bits(moves))
    whole = (1<<len(A))-1
    return sum(dfs(v,whole^(1<<v),5) for v in range(len(A)))//2

def legal(A,pool):
    # Filter out extensions in which the new vertex completes a P6.
    pool = np.array(pool,dtype=np.int32)
    for vs in combinations(range(len(A)),5):
        S = sum(1<<v for v in vs)
        if any((A[v]&S).bit_count()>2 for v in vs):
            continue
        C = component(A,vs[0],S)
        D = S^C
        if D and component(A,next(bits(D)),D)!=D:
            continue
        e = [v for v in bits(C) if (A[v]&C).bit_count()<2]
        f = [v for v in bits(D) if (A[v]&D).bit_count()<2]
        bad = [(1<<i)|(1<<j) for i in e for j in f] if D else [1<<i for i in e]
        for m in bad:
            pool = pool[(pool&S)!=m]
        if not len(pool):
            break
    return list(map(int,pool))

def guarded(A):
    n = len(A)
    whole = (1<<n)-1
    N = [a|(1<<i) for i,a in enumerate(A)]
    def dil(m):
        u = 0
        for i in bits(m):
            u |= N[i]
        return u
    K = component(A,5,whole&~(N[1]|N[2]))
    L = component(A,5,K&~N[3])
    B = K&dil(L)&~L
    W = [K&~m for m in N]
    hist = []
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D = list(map(dil,W))
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W==T:
            return N,K,L,B,W,hist
        W = T

def strong(A,rp):
    N,K,L,B,W,hist = guarded(A)
    if L.bit_count()<4 or not W[3]&32 or not (N[5]&W[4]&(1<<rp)):
        return None
    for y in bits(B):
        R = N[5]&W[y]
        assert R and not R&~B
        for r in bits(R):
            common = N[r]
            for z in bits(L):
                if not (N[r]&W[z]&L):
                    return None
                common &= W[z]
            if common:
                return None
    return N,K,L,B,W,hist

def fp(A,k):
    n = len(A)
    N = [a|(1<<i) for i,a in enumerate(A)]
    @lru_cache(None)
    def dil(m):
        u = 0
        for i in bits(m):
            u |= N[i]
        return u
    rows = np.array(N,dtype=np.uint64)
    V = np.full((n,)*k,np.uint64((1<<n)-1))
    for ax in range(k):
        shape = [1]*k
        shape[ax] = n
        V &= ~rows.reshape(shape)
    I = tuple(map(np.array,zip(*combinations_with_replacement(range(n),k))))
    hist = []
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        if not hist[-1]: break
        vals,inv = np.unique(V,return_inverse=True)
        D = np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(k):
            M = D.swapaxes(0,ax)
            D = np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                          for u in N]).swapaxes(0,ax)
        T = V&D
        if np.array_equal(T,V): break
        V = T
    return hist,int(np.count_nonzero(V[I])),len(I[0])

cases = [
    ('empty',[42,64,164,146,137,0],
     [(y,[7001]) for y in (552,616,681,745,809,873,937,1001,1896,1897,2025)]
     + [(y,[4433]) for y in (2921,3049,3945,4073)]),
    ('even',[42,85,242,489,0],
     [(None,[1993,2641]),(169,[2880,5877]),(233,[4041,2816,4689]),
      (424,[2129,1088]),(425,[3529,2129]),(488,[4041,6225]),(489,[2129,1152]),
      (681,[3561,2368,10217]),(745,[4057,6400,8441]),(936,[2129,1513]),
      (937,[3529,2129]),(1000,[4041,6225]),(1001,[4041,6225]),
      (1513,[2129]),(2025,[2129])])]
for name,pins,cases1 in cases:
    base = [(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: base=add(base,m)
    n0 = len(base)
    pool = legal(base,range(1<<n0))
    connected = evades = 0
    for m in pool:
        A = add(base,m)
        whole = (1<<len(A))-1
        if component(A,0,whole)==whole:
            connected += 1
            evades += bool(guarded(A)[4][3]&32)
    print(name,"all one-vertex extensions: P6-free/connected/guarded root survives",
          len(pool),connected,evades,flush=True)
    successes = []
    best = None
    for y,helpers in cases1:
        A = base[:]
        tail = ([] if y is None else [y])+helpers
        for t in tail: A=add(A,t)
        n = len(A)
        N,K,L,B,W,_ = guarded(A)
        rp = 9 if y is None else n0
        escapes = N[rp]&W[5]&~N[3]
        required = 32|B
        optional = ((1<<n)-1)&~(required|14)
        opts = optional
        candidates = []
        while True:
            m = required|opts
            if m&escapes:
                candidates.append(m)
            if not opts: break
            opts=(opts-1)&optional
        for m in sorted(legal(A,candidates),key=lambda p:(p.bit_count(),p)):
            H = add(add(A,m),m)
            # P6 has no false twins, so duplicating the new vertex cannot
            # introduce a P6 after legal() accepts it. Check by counting too.
            out = strong(H,rp)
            if not out:
                continue
            assert count6(H)==0 and component(H,0,(1<<len(H))-1)==(1<<len(H))-1
            triple = fp(H,3)
            successes.append((y,len(H),triple[1]))
            key = (len(H),sum(a.bit_count() for a in H),tuple(tail+[m,m]))
            if best is None or key<best[0]:
                best = key,H,rp,out,triple
            break
    print(name,"nonuniform guarded witnesses (first trace,order,surviving unrestricted openings)",
          successes,flush=True)
    if best:
        (n,twice,tail),H,rp,(N,K,L,B,W,hist),triple = best
        print("best append after core",tail,"order/edges/P6",n,twice//2,count6(H))
        print("guarded history",hist,"K,L,B",*[list(bits(m)) for m in (K,L,B)])
        print("all first moves and fixed replies",[(y,list(bits(N[5]&W[y]))) for y in bits(B)])
        print("fixed reply",rp,"to 3->4; z and responses",
              [(z,list(bits(N[rp]&W[z]))) for z in bits(L)])
        print("unrestricted 1,2,3",fp(H,1),fp(H,2),triple,flush=True)
```
