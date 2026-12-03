```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def component(A,r,mask):
    seen = front = mask & (1<<r)
    while front:
        nb = 0
        for v in bits(front):
            nb |= A[v]
        front = nb & mask & ~seen
        seen |= front
    return seen

def masks(A):
    # Deleting the new vertex from an induced P6 leaves one or two paths.
    n = len(A)
    pool = np.arange(1<<n,dtype=np.int32)
    keep = np.ones(1<<n,dtype=bool)
    for vs in combinations(range(n),5):
        m = sum(1<<v for v in vs)
        if any((A[v]&m).bit_count()>2 for v in vs):
            continue
        cc = component(A,vs[0],m)
        rest = m^cc
        if rest and component(A,next(bits(rest)),rest)!=rest:
            continue
        def ends(S):
            return [v for v in bits(S) if (A[v]&S).bit_count()<2]
        e = ends(cc)
        if not e:
            continue
        patterns = [1<<v for v in e] if not rest else [
            (1<<v)|(1<<w) for v in e for w in ends(rest)]
        if patterns:
            tr = pool & m
            for pat in patterns:
                keep &= tr!=pat
    return [int(x) for x in pool[keep]]

def count6(A):
    def dfs(v,avail,k):
        moves = A[v]&avail
        if k==1:
            return moves.bit_count()
        return sum(dfs(w,avail&~A[v]&~(1<<w),k-1) for w in bits(moves))
    whole = (1<<len(A))-1
    return sum(dfs(v,whole^(1<<v),5) for v in range(len(A)))//2

def carrier(A,need):
    whole = (1<<len(A))-1
    if component(A,0,whole)!=whole:
        return 0
    S = component(A,5,whole & ~(6|A[1]|A[2]))
    while need&S==need:
        bad = sum(1<<r for r in bits(S) if any(not (A[r]&S&~A[c])
                                                for c in bits(A[r]&~S)))
        if not bad:
            return S
        S &= ~bad
    return 0

def check(A,S,yp):
    H = A[:]
    for v in bits(S):
        H = add(H,H[v])
    n = len(H)
    whole = (1<<n)-1
    N = [a|(1<<i) for i,a in enumerate(H)]
    K = component(H,5,whole&~(N[1]|N[2]))
    L = component(H,5,K&~N[3])
    def dil(m):
        ans = 0
        for v in bits(m):
            ans |= N[v]
        return ans
    W = [K&~m for m in N]
    while True:
        D = [dil(m) for m in W]
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W==T: break
        W = T
    B = K&dil(L)&~L
    assert W[3]&32 and W[4]&(1<<yp) and N[5]&(1<<yp)
    for y in bits(B):
        R = N[5]&W[y]
        assert R and not R&~B
        assert all(N[r]&W[z] for r in bits(R) for z in bits(L))
    p = count6(H)
    assert p==0
    rows = np.array(N,dtype=np.uint64)
    V = np.uint64(whole)&~(rows[:,None,None]|rows[None,:,None]|rows[None,None,:])
    I = tuple(map(np.array,zip(*combinations_with_replacement(range(n),3))))
    hist = []
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals,inv = np.unique(V,return_inverse=True)
        D = np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(3):
            M = D.swapaxes(0,ax)
            D = np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                          for u in N]).swapaxes(0,ax)
        T = V&D
        if np.array_equal(T,V): break
        V = T
    return n,p,hist

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A = [(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    b = len(A)
    pool = masks(A)
    ys = [m for m in pool if m&62==40]
    print(name,len(pool),"distinct fresh first-reply traces",len(ys),flush=True)
    no = []
    for y in ys:
        J = add(A,y)
        need = 32 | (1<<b)
        candidates = [None] + masks(J)
        best = None
        for t in candidates:
            H = J if t is None else add(J,t)
            S = carrier(H,need)
            if S:
                key = (len(H)+S.bit_count(),sum(a.bit_count() for a in H),t or 0)
                if best is None or key<best[0]:
                    best = key,H,S,t
        if best is None:
            no.append(y)
            continue
        _,H,S,t = best
        print("  y/helper/double",y,t,list(bits(S)),"order/P6/triples",check(H,S,b))
    print("not realized with <=1 helper before doubling:",no,flush=True)
```
