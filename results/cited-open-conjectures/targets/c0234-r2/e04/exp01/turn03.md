```python
import numpy as np
from math import gcd

def run(q, ns):
    S = range(q)
    def mul(a,b):
        if q == 5:
            return a*b % 5
        a2 = (a << 1) ^ (7 if a & 2 else 0)
        return (a if b & 1 else 0) ^ (a2 if b & 2 else 0)
    A = np.uint8([[a ^ b if q == 4 else (a+b)%5 for b in S] for a in S])
    M = np.uint8([[mul(a,b) for b in S] for a in S])
    N = np.uint8([next(b for b in S if A[a,b] == 0) for a in S])
    I = np.uint8([0]+[next(b for b in S if M[a,b] == 1) for a in range(1,q)])

    def path(edges, B):
        # Rows indexed by matching size; columns are independent words.
        f = g = np.ones((1,B),np.uint8)
        for e in edges:
            h = np.zeros((max(len(f),len(g)+1),B),np.uint8)
            h[:len(f)] = f
            h[1:1+len(g)] = A[h[1:1+len(g)], M[e,g]]
            g,f = f,h
        return f

    def verify(c):
        n = len(c); k = 2*n-4
        w = [1]
        for e in c[:-1]:
            w.append(int(I[M[e,w[-1]]]))
        assert c[-1] == N[I[M[w[-1],w[0]]]]
        L = [0]*(k+1); R = L.copy()
        seen = [set(),set()]
        for j,d in enumerate(w+[int(N[x]) for x in w]):
            side = j%2
            v,other = (L,R) if not side else (R,L)
            seen[side].add(tuple(v))
            v[0] = int(A[v[0],d])
            for i in range(2,k+1):
                t = M[R[0],L[i-2]] if i%4 >= 2 else M[L[0],R[i-2]]
                v[i] = int(A[t,N[other[i]]])
                if i == 2 and not side:
                    L[1] = L[2]
            assert L[1] == L[2] and R[1] == 0
            assert all(A[L[i],R[i]] == (M[R[0],L[i-2]] if i%4 >= 2
                       else M[L[0],R[i-2]]) for i in range(2,k+1))
        assert not any(L+R) and [len(s) for s in seen] == [n,n]
        return ''.join(map(str,c)), ''.join(map(str,w))

    # Visit a different slice of the SAME normalized weight search:
    # c_{m+i}=-c_i, c_m=-1, n=2m. A miss in this slice is not an obstruction.
    for n in ns:
        m = n//2; size = (q-1)**(m-1)
        stride = 104729
        assert gcd(stride,size) == 1
        limit = min(size, 524288)
        processed = survivors = hits = 0
        witness = None
        for start in range(0,limit,2048):
            B = min(2048,limit-start)
            ix = ((np.arange(start,start+B,dtype=np.int64)*stride + 1729) % size)
            half = []
            for _ in range(m-1):
                ix,d = np.divmod(ix,q-1)
                half.append((1+d).astype(np.uint8))
            half.append(np.full(B,N[1],np.uint8))
            c = half+[N[a] for a in half]
            o = e = np.ones(B,np.uint8)
            for x,y in zip(c[::2],c[1::2]):
                o,e = M[o,x], M[e,y]
            valid = np.flatnonzero(A[o,e]==0)
            processed += B
            survivors += len(valid)
            if not len(valid):
                continue
            c = [a[valid] for a in c]
            f = path(c[:-1],len(valid))
            h = path(c[1:-2],len(valid))
            f[1:] = A[f[1:],M[c[-1],h]]
            assert np.all(f[0]==1) and not np.any(f[1]) and not np.any(f[-1])
            ok = np.flatnonzero(~np.any(f[1:],axis=0))
            hits += len(ok)
            if len(ok):
                witness = verify([int(a[ok[0]]) for a in c])
                break
        print("q n signed-half-words-tested constant-survivors hits (c,w):",
              q,n,processed,survivors,hits,witness,flush=True)

run(4,[26,28,30])
run(5,[22,24,28])
```
