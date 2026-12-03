```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np

def check(n):
    h = 2*n + 1
    triples = sorted(tuple(sorted(i if s else h-i for i,s in zip(a,sg)))
                     for a in combinations(range(1,n+1),3)
                     for sg in product((0,1), repeat=3))
    index = {t:i for i,t in enumerate(triples)}
    V = np.array(triples, dtype=np.int16).T.copy()
    X,Y,Z = V
    N = len(triples)
    def signed(t):
        return tuple(int(i if i<=n else i-h) for i in t)
    def lift(a):
        t = triples[a]
        used = {min(i,h-i) for i in t}
        return list(reversed(t)) + [h-i for i in range(1,n+1) if i not in used]

    @lru_cache(None)
    def up(a):
        # Right reflections give precisely the same neighbors as left reflections.
        # Reflections supported only on the tail cannot leave the coset.
        m = lift(a)
        out = []
        def visit(v):
            first,tail = v[:3],v[3:]
            if not (first[0]>first[1]>first[2]): return
            if any(i<=n for i in tail) or tail!=sorted(tail,reverse=True): return
            b = index[tuple(reversed(first))]
            if b>a:
                assert np.all(V[:,a]<=V[:,b])
                out.append(b)
        for i in range(3):
            v = m.copy()
            v[i] = h-v[i]
            visit(v)
            for j in range(i+1,n):
                for negate in (False,True):
                    v = m.copy()
                    v[i],v[j] = (h-m[j],h-m[i]) if negate else (m[j],m[i])
                    visit(v)
        assert len(out)==len(set(out))
        return np.array(sorted(out),dtype=np.int32)

    terms = []
    levels = np.arange(h,dtype=np.int16)[:,None]
    for k in range(3):
        r,s = sorted(set(range(3))-{k})
        lo,hi = V[r],V[s]
        contribution = levels-1-(lo<=levels)-(hi<=levels)-(h-lo<=levels)-(h-hi<=levels)
        flipped = h-V
        flipped[k] = V[k]
        terms.append((lo,hi,contribution,*np.sort(flipped,axis=0)))

    # A,B,C in a failure use at most nine absolute labels. Keeping those
    # and one unused label per nonempty gap gives rank at most 19.
    high = np.zeros((h,h),dtype=np.int16)
    intervals = need_count = unique_witness = 0
    for b in sorted(range(N),key=lambda i: triples[i][1]<=n):
        u,v,w = triples[b]
        ideal = (X<=u)&(Y<=v)&(Z<=w)
        intervals += int(ideal.sum())
        D = np.zeros(N,dtype=np.int16)
        for lo,hi,f,F,G,H in terms:
            D += np.where(lo>u,f[u],np.where(hi>v,f[v],f[w]))
            D += (F<=u)&(G<=v)&(H<=w)
        assert np.all(D[ideal]>=D[b])
        if n==5 and signed(triples[b])==(-4,-2,-1):
            a = index[(1,2,h-3)]
            ns = up(a)
            print("seed maximal lifts x,w:",signed(lift(a)),signed(lift(b)),
                  "D(B),D(A):",int(D[b]),int(D[a]),
                  "all upward maximal neighbors in interval:",
                  [(signed(triples[y]),int(D[y])) for y in ns if ideal[y]],flush=True)
        pos = ideal & (D>D[b])
        if not pos.any(): continue
        high.fill(0)
        np.maximum.at(high,(X[pos],Y[pos]),Z[pos])
        rev = high[::-1,::-1]
        for k in (0,1):
            np.maximum.accumulate(rev,axis=k,out=rev)
        need = np.flatnonzero(ideal & (D==D[b]) & (Z<=high[X,Y]))
        need_count += len(need)
        for a in need:
            ns = up(int(a))
            num = int(pos[ns].sum())
            unique_witness += int(num==1)
            if not num:
                cs = np.flatnonzero(pos & (X>=X[a]) & (Y>=Y[a]) & (Z>=Z[a]))
                c = cs[np.argmax(D[cs])]
                print("FOUND n,A,B,C:",n,*(signed(triples[i]) for i in (a,b,c)),
                      "degrees:",*map(int,D[[a,b,c]]),
                      "all upward maximal neighbors:",
                      [(signed(triples[y]),int(D[y])) for y in ns if ideal[y]],flush=True)
                return True
    print("n,triples,intervals,zero with positive above,exactly one positive maximal neighbor,failures:",
          n,N,intervals,need_count,unique_witness,0,flush=True)
    return False

for n in (5,18,19):
    if check(n): break
```
