```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

# Cover arbitrary rank promotions and reversed cutoffs based on the
# distinguished singleton 01. For ANY table A, take every X such that
# (number of 01 pairs in X, |X|) belongs to A. No threshold, linearity,
# or bound on the number of promoted ranks is imposed.
end = monotonic() + 265

def singleton_tables(m,s,d,seconds):
    n,K = 2*m+s,d+1
    W = n+1
    limit = min(end,monotonic()+seconds)
    target = comb(n,d)
    assert n <= 60
    def tick():
        if monotonic()>limit:
            raise TimeoutError

    # After fixing j copies of 01, every other pair is the chain
    # 00 < 10 < 11. Its rank enumerator is 1+x+x^2.
    w = np.zeros((m+1,W),dtype=np.int64)
    poly = [comb(s,i) for i in range(s+1)]
    for j in reversed(range(m+1)):
        w[j,j:j+len(poly)] = [comb(m,j)*v for v in poly]
        a = [0]*(len(poly)+2)
        for i,v in enumerate(poly):
            for h in range(3):
                a[i+h] += v
        poly = a
    assert list(map(int,w.sum(axis=0))) == [comb(n,k) for k in range(W)]
    allbits = sum(1 << (j*W+k) for j in range(m+1) for k in range(W) if w[j,k])
    nb = ((m+1)*W+7)//8

    # Two distinct nonempty cells (j,k),(j',k') contain a comparable
    # pair iff |k-k'| >= |j-j'|. Necessity follows one addition at a
    # time. For sufficiency, keep min(j,j') common 01 states and use
    # 00->01 or 01->11 on the excess singleton positions. The remaining
    # chains and tail realize every needed pair of nested residual ranks.
    # Thus in increasing j, selected k's satisfy |delta k| < delta j.
    # The DP may move k by one on a skipped column, never on a used one.
    def step(old,row):
        new = old+row
        np.maximum(new[...,1:],old[...,:-1],out=new[...,1:])
        np.maximum(new[...,:-1],old[...,1:],out=new[...,:-1])
        return new

    def decode(masks):
        buf = b''.join(x.to_bytes(nb,'little') for x in masks)
        a = np.frombuffer(buf,np.uint8).reshape(len(masks),nb)
        a = np.unpackbits(a,axis=1,bitorder='little')[:,:(m+1)*W]
        return a.reshape(-1,m+1,W)

    def above(masks):
        out = []
        for i in range(0,len(masks),128):
            tick()
            batch = masks[i:i+128]
            rows = decode(batch)
            old = np.zeros((len(batch),W),np.int64)
            for j in range(m+1):
                old = step(old,rows[:,j,:]*w[j])
            out.extend((int(z),M) for z,M in zip(old.max(axis=1),batch) if z>target)
        return out

    def recover(M):
        rows = decode([M])[0]*w
        hist = [np.zeros(W,np.int64)]
        for row in rows:
            hist.append(step(hist[-1],row))
        k = int(hist[-1].argmax())
        size = int(hist[-1][k])
        chosen = []
        for j in reversed(range(m+1)):
            z = hist[j+1][k]
            if rows[j,k] and hist[j][k]+rows[j,k]==z:
                chosen.append((j,k))
            else:
                k = next(a for a in (k,k-1,k+1) if 0<=a<W and hist[j][a]==z)
        assert sum(int(w[j,k]) for j,k in chosen)==size
        assert all(abs(k-v)<abs(j-u) for i,(j,k) in enumerate(chosen)
                   for u,v in chosen[i+1:])
        return size,chosen

    # A bit at j*W+k means this assignment extends to cell (j,k).
    # Multiplication by a partial word is a union of integer shifts.
    @lru_cache(None)
    def refs(shape):
        tick()
        b,L,R,t = shape
        U = m-b-L-R
        fixed = {}
        for e in range(b+1):
            for l in range(b-e+1):
                for r in range(b-e-l+1):
                    f = b-e-l-r
                    for a in range(t+1):
                        fixed[r*W+l+r+2*f+a] = (e,l,r,f,a)
        free = (1 << (s-t+1))-1
        for _ in range(U):
            free = free | (free<<1) | (free<<2) | (free<<(W+1))
        D = {}
        for x in range(L+1):
            tick()
            for y in range(R+1):
                z = free
                for _ in range(L-x):  # 0*: 00,01
                    z |= z<<(W+1)
                for _ in range(x):    # 1*: 10,11
                    z = (z<<1)|(z<<2)
                for _ in range(R-y):  # *0: 00,10
                    z |= z<<1
                for _ in range(y):    # *1: 01,11
                    z = (z<<(W+1))|(z<<2)
                for shift,(e,l,r,f,a) in fixed.items():
                    D[z<<shift] = (e,l,r,f,L-x,x,R-y,y,U,a)
        assert all(v and not(v & ~allbits) for v in D)
        return D

    shapes = [(b,L,K-t-2*b-L,t) for t in range(min(s,K)+1)
              for b in range((K-t)//2+1) if K-t-b<=m
              for L in range(K-t-2*b+1)]
    # Prefer probes whose pair-state counts resemble a typical K-set.
    def priority(sh):
        b,L,R,t = sh
        den = n*(n-1)
        return (abs(b*den-m*K*(K-1)) + abs(L*den-m*K*(n-K)) +
                abs(R*den-m*K*(n-K)) + (n-1)*abs(t*n-s*K),sh)
    shapes.sort(key=priority)
    nodes = 0
    root_shape = None

    @lru_cache(None)
    def search(allowed):
        nonlocal nodes,root_shape
        nodes += 1
        tick()
        size,chosen = recover(allowed)
        if size<=target:
            return None
        F = sum(1<<(j*W+k) for j,k in chosen)
        best = None
        tried = 0
        for sh in shapes:
            D = refs(sh)
            if not all(F&v for v in D):
                continue
            # A legal descendant must omit some trace on this whole shape.
            cuts = sorted({allowed&v for v in D},key=int.bit_count)
            minimal = []
            for i,c in enumerate(cuts):
                if i%128==0:
                    tick()
                if not any((c&a)==a for a in minimal):
                    minimal.append(c)
            kids = above([allowed^c for c in minimal])
            if not kids:
                if nodes==1:
                    root_shape = sh
                return None
            if best is None or len(kids)<len(best):
                best = kids
            tried += 1
            if len(best)==1 or tried>=4:
                break
        if best is None:
            cert = [(sh,next(v for M,v in refs(sh).items() if not (M&F)))
                    for sh in shapes]
            return size,chosen,cert
        for _,child in sorted(best):
            sol = search(child)
            if sol is not None:
                return sol
        return None

    try:
        sol = search(allbits)
        if sol is not None:
            print("COUNTEREXAMPLE m,s,d,size,bound",m,s,d,sol[0],target,
                  "selected (#01,rank) cells",sol[1],
                  "missing (nine-word vector,tail ones) per probe",sol[2],flush=True)
            return "FOUND",nodes,None
        # The complete d-layer attains this bound.
        return "EXACT",nodes,root_shape
    except TimeoutError:
        return "UNRESOLVED",nodes,None
    finally:
        refs.cache_clear()
        search.cache_clear()

counts = Counter()
for offset in (0,2):
    for m in (*range(5,19),20,22,24,26):
        line = []
        for s in (0,1,4):
            d = (2*m+s-2)//2-offset
            if d<4:
                continue
            if monotonic()>=end:
                break
            status,nodes,sh = singleton_tables(m,s,d,3.8)
            counts[status] += 1
            if status=="FOUND":
                raise SystemExit
            line.append((s,d,comb(2*m+s,d),status,nodes,sh))
        if line:
            print("m",m,"(tail,d,bound,status,nodes,single universal probe if found)",
                  line,flush=True)
        if monotonic()>=end:
            break
    if monotonic()>=end:
        break
print("TOTAL",dict(counts))
```
