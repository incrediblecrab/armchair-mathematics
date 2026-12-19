```python
from math import prod
import numpy as np
import sys
assert sys.byteorder == "little"

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def component(A,r,allowed):
    seen = front = (1<<r) & allowed
    while front:
        nb = 0
        for v in bits(front):
            nb |= A[v]
        front = nb & allowed & ~seen
        seen |= front
    return seen

def paths(A,t,weights):
    def dfs(v,avail,k):
        if not k:
            return weights[v]
        return weights[v]*sum(dfs(w,avail & ~A[v] & ~(1<<w),k-1)
                              for w in bits(A[v]&avail))
    return sum(dfs(v,((1<<len(A))-1)^(1<<v),t-1) for v in range(len(A)))//2

def graph(name):
    empty = name=="empty"
    pins = [42,64,164,146,137,0,2218] if empty else [42,85,242,489,0,184,1152]
    A = [(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins:
        A = add(A,m)
    zero = 11 if empty else 10
    main = [i for i in range(12) if i!=zero]
    sizes = [1,5,1,5,5,5,5,5,1,1,1] if empty else [5,5,5,6,5,5,1,1,1,1,5]
    q = 5 if empty else 7
    sizes += [5,6+q]*7
    s = len(main)
    reps = main+[12,zero]+[None]*12
    blocks = []
    nxt = 13
    for size,rep in zip(sizes,reps):
        vs = [] if rep is None else [rep]
        extra = size-len(vs)
        blocks.append(vs+list(range(nxt,nxt+extra)))
        nxt += extra
    sk = [0]*len(blocks)
    inner = []
    for j,size in enumerate(sizes):
        H = [0]*size
        for a in range(size):
            for b in range(a):
                if j<s:
                    yes = (a-b)%size not in (1,size-1)
                elif (j-s)%2==0:
                    yes = (a-b)%size in (1,size-1)
                elif a<6:
                    yes = a-b in (1,5)
                elif b<6:
                    yes = True
                else:
                    yes = a-b not in (1,q-1)
                if yes:
                    H[a] |= 1<<b
                    H[b] |= 1<<a
        inner.append(H)
        for k in range(j):
            if j<s:
                yes = A[main[j]]>>main[k]&1
            elif (j-s)%2==0:
                yes = A[12]>>main[k]&1 if k<s else (k-s)%2==0
            else:
                yes = k==j-1
            if yes:
                sk[j] |= 1<<k
                sk[k] |= 1<<j
    G = [0]*nxt
    bm = [sum(1<<v for v in vs) for vs in blocks]
    for j,vs in enumerate(blocks):
        ext = sum(bm[k] for k in bits(sk[j]))
        for a,v in enumerate(vs):
            G[v] = ext | sum(1<<vs[b] for b in bits(inner[j][a]))
    assert [a&8191 for a in G[:13]] == A
    return G,sk,inner,blocks

def guarded(G):
    n = len(G)
    N = [a|(1<<i) for i,a in enumerate(G)]
    K = component(G,5,((1<<n)-1)&~(N[1]|N[2]))
    L = component(G,5,K&~N[3])
    def dil(m):
        v = 0
        for i in bits(m):
            v |= N[i]
        return v
    B = K&dil(L)&~L
    assert all(G[y]&L==L and G[y]&8 for y in bits(B))
    W = [K&~m for m in N]
    hist = []
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D = [dil(m) for m in W]
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if T==W:
            break
        W = T
    assert W[3]&32
    print("guarded",hist,"K,L,boundary",*[list(bits(m)) for m in (K,L,B)])
    for y in bits(B):
        R = N[5]&W[y]
        assert R and not R&~B
        for yp in bits(R):
            assert all(N[yp]&W[z] for z in bits(L))
        if y==4:
            print("move 3->4 fixed replies",list(bits(R)))
            yp = next(bits(R))
            print("using reply",yp,"for all z:",[(z,list(bits(N[yp]&W[z]))) for z in bits(L)])

def unrestricted(G,sk,blocks,h):
    n = len(G)
    g = (n+63)//64
    U = (1<<64)-1
    N = [m | (1<<i) for i,m in enumerate(G)]
    words = np.array([[(m>>(64*w))&U for m in N] for w in range(g)],dtype=np.uint64)
    x = np.arange(n,dtype=np.int32)
    lo = np.minimum(x[:,None],x)
    hi = np.maximum(x[:,None],x)
    tri = x*(x+1)//2
    tet = x*(x+1)*(x+2)//6
    b,a = np.tril_indices(n)
    if h==1:
        I = (x,)
        idx = x
    elif h==2:
        I = (a,b)
        idx = lo+tri[hi]
    else:
        cnt = (x+1)*(x+2)//2
        I = (np.concatenate([a[:k] for k in cnt]),np.concatenate([b[:k] for k in cnt]),
             np.repeat(x,cnt))
        idx = np.empty((n,n,n),dtype=np.int32)
        for c in range(n):
            idx[:,:,c] = np.minimum(lo,c)+tri[np.maximum(lo,np.minimum(hi,c))]+tet[np.maximum(hi,c)]
    T = len(I[0])
    assert np.array_equal(idx[I],np.arange(T))
    W = np.zeros((g,T),dtype=np.uint64)
    for pos in I:
        W |= words[:,pos]
    W = ~W
    W[-1] &= np.uint64(((1<<n)-1)>>(64*(g-1)))
    nb = (n+7)//8
    lut = np.zeros((nb,256,g),dtype=np.uint64)
    for j in range(nb):
        for v in range(1,256):
            bb = v&-v
            k = 8*j+bb.bit_length()-1
            lut[j,v] = lut[j,v^bb]
            if k<n:
                lut[j,v] |= words[:,k]
    own = [[list(bits(N[v]&sum(1<<w for w in vs))) for v in vs] for vs in blocks]
    def move(M):
        agg = np.stack([np.bitwise_and.reduce(M[vs],axis=0) for vs in blocks])
        out = np.empty_like(M)
        for j,vs in enumerate(blocks):
            common = np.bitwise_and.reduce(agg[list(bits(sk[j]))],axis=0)
            for v,local in zip(vs,own[j]):
                out[v] = common & np.bitwise_and.reduce(M[local],axis=0)
        return out
    pc = np.array([v.bit_count() for v in range(256)],dtype=np.uint8)
    hist = []
    while True:
        hist.append(int(pc[W.view(np.uint8)].sum()))
        if not hist[-1]:
            break
        D = np.zeros_like(W)
        for j in range(nb):
            byte = W[j//8].view(np.uint8).reshape(T,8)[:,j%8]
            for w in range(g):
                D[w] |= lut[j,:,w][byte]
        changed = False
        for w in range(g):
            F = D[w][idx]
            for ax in range(h):
                F = move(F.swapaxes(0,ax)).swapaxes(0,ax)
            val = W[w]&F[I]
            changed |= not np.array_equal(val,W[w])
            W[w] = val
        if not changed:
            break
    print("unrestricted",h,"states",hist,"nonempty openings",
          np.count_nonzero(np.bitwise_or.reduce(W,axis=0)),"/",T,flush=True)

for name in ("empty","even"):
    G,sk,inner,blocks = graph(name)
    n = len(G)
    allv = (1<<n)-1
    assert component(G,0,allv)==allv
    deg = [a.bit_count() for a in G]
    folds = sum(not (a & ~(b | (1<<w))) for v,a in enumerate(G)
                for w,b in enumerate(G) if v!=w)
    print(name,"order,edges,deg0,min degree,min nonneighbors,folds",
          n,sum(deg)//2,deg[0],min(deg),n-1-max(deg),folds)
    # P5 and P6 have no proper nonsingleton modules, so each induced
    # copy is wholly inside one block or uses one vertex per block.
    for t in (5,6):
        P = [((1<<(i+1)) if i+1<t else 0) | ((1<<(i-1)) if i else 0) for i in range(t)]
        assert all(any(P[v]&m not in (0,m) for v in bits(((1<<t)-1)^m))
                   for m in range(1,1<<t) if 1<m.bit_count()<t)
        inside = sum(paths(H,t,[1]*len(H)) for H in inner)
        across = paths(sk,t,list(map(len,blocks)))
        print("P",t,"inside/across",inside,across)
        if t==6:
            assert inside+across==0
    guarded(G)
    for h in (1,2,3):
        unrestricted(G,sk,blocks,h)
```
