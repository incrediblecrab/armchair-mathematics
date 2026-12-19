```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def add(A,m):
    return [x | (((m>>i)&1)<<len(A)) for i,x in enumerate(A)] + [m]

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
        nb = A[v]&M
        if k==1:
            return nb.bit_count()
        return sum(dfs(w,M&~A[v]&~(1<<w),k-1) for w in bits(nb))
    return sum(dfs(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))//2

def guarded(A):
    n = len(A)
    full = (1<<n)-1
    N = [a|(1<<i) for i,a in enumerate(A)]
    def dil(m):
        u = 0
        for i in bits(m):
            u |= N[i]
        return u
    K = component(A,5,full&~(N[1]|N[2]))
    L = component(A,5,K&~N[3])
    B = K&dil(L)&~L
    W = [K&~m for m in N]
    hist = []
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D = [dil(m) for m in W]
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W==T:
            break
        W = T
    return N,L,B,W,hist

def strong(A,rp):
    N,L,B,W,hist = guarded(A)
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
    return N,L,B,W,hist

def fp(A,k):
    n = len(A)
    N = [a|1<<i for i,a in enumerate(A)]
    @lru_cache(None)
    def dil(m):
        ans = 0
        for v in bits(m):
            ans |= N[v]
        return ans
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
    best = None
    successes = []
    for y,helpers in cases1:
        A = base[:]
        tail = ([] if y is None else [y])+helpers
        for t in tail: A=add(A,t)
        n = len(A)
        N,L,B,W,_ = guarded(A)
        rp = 9 if y is None else len(base)
        # Bridge 5 to a former safe reply to the cop moving to 5.
        # The two new bridge vertices are false twins.
        escapes = N[rp]&W[5]&~N[3]
        if not escapes: continue
        required = 32|B
        optional = ((1<<n)-1)&~(required|14)
        opts = optional
        found = False
        while True:
            m = required|opts
            if m&escapes:
                H = add(add(A,m),m)
                out = strong(H,rp)
                if out and count6(H)==0:
                    if not found: successes.append(y)
                    found=True
                    key=(len(H),sum(a.bit_count() for a in H),tuple(tail+[m,m]))
                    if best is None or key<best[0]: best=key,H,rp,out
            if not opts: break
            opts=(opts-1)&optional
    print(name,"first-reply traces realized with nonuniform answers by two bridges",
          successes,flush=True)
    if best is None: continue
    (n,twice,tail),H,rp,(N,L,B,W,hist)=best
    print("best append after core",tail,"order,edges,P6",n,twice//2,count6(H),
          "connected",component(H,0,(1<<n)-1)==(1<<n)-1)
    print("guarded history",hist,"L",list(bits(L)),"boundary",list(bits(B)))
    for y in bits(B):
        print("3 ->",y,"fixed replies",list(bits(N[5]&W[y])))
    print("for 3->4 and fixed reply",rp,"z : all surviving replies",
          [(z,list(bits(N[rp]&W[z]))) for z in bits(L)])
    for k in (1,2,3):
        print("unrestricted",k,fp(H,k),flush=True)
```
