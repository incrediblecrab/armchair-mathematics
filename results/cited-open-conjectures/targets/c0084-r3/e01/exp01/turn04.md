```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np

def run(n, previous):
    h = 2*n+1
    T = sorted(tuple(sorted(i if s else h-i for i,s in zip(a,sg)))
               for a in combinations(range(1,n+1),3)
               for sg in product((0,1), repeat=3))
    V = np.array(T,dtype=np.int16).T.copy()
    X,Y,Z = V
    N = len(T)
    ix = np.full((h,h,h),-1,dtype=np.int32)
    ix[tuple(V)] = np.arange(N)

    @lru_cache(None)
    def up(a):
        t = T[a]
        used = {min(i,h-i) for i in t}
        m = list(t[::-1])+[h-i for i in range(1,n+1) if i not in used]
        ans = []
        def check(v):
            if not v[0]>v[1]>v[2]: return
            tail = v[3:]
            if any(k<=n for k in tail) or tail!=sorted(tail,reverse=True): return
            dest = tuple(v[2::-1])
            if dest!=t and all(i<=j for i,j in zip(t,dest)):
                ans.append(int(ix[dest]))
        for i in range(3):
            v = m.copy()
            v[i] = h-v[i]
            check(v)
            for j in range(i+1,n):
                v = m.copy()
                v[i],v[j] = m[j],m[i]
                check(v)
                v[i],v[j] = h-m[j],h-m[i]
                check(v)
        assert len(set(ans))==len(ans)
        return np.array(ans,dtype=np.int32)

    terms = []
    levels = np.arange(h,dtype=np.int16)[:,None]
    for k in range(3):
        i,j = [z for z in range(3) if z!=k]
        l,r = V[i],V[j]
        tab = levels-1-(l<=levels)-(r<=levels)-(h-l<=levels)-(h-r<=levels)
        flipped = h-V
        flipped[k] = V[k]
        terms.append((l,r,tab,*np.sort(flipped,axis=0)))
    Q = np.empty((N,N),dtype=np.int16) if n<=9 else None
    high = np.zeros((h,h),dtype=np.int16)
    need_count = unique = 0
    for b,(u,v,w) in enumerate(T):
        I = (X<=u)&(Y<=v)&(Z<=w)
        D = np.zeros(N,dtype=np.int16)
        for l,r,tab,f,g,k in terms:
            D += np.where(l>u,tab[u],np.where(r>v,tab[v],tab[w]))
            D += (f<=u)&(g<=v)&(k<=w)
        assert np.all(D[I]>=D[b])
        if Q is not None:
            Q[:,b] = np.where(I,D-D[b],-1)
        pos = I & (D>D[b])
        if not pos.any(): continue
        high.fill(0)
        np.maximum.at(high,(X[pos],Y[pos]),Z[pos])
        rev = high[::-1,::-1]
        for k in (0,1):
            np.maximum.accumulate(rev,axis=k,out=rev)
        need = np.flatnonzero(I & (D==D[b]) & (Z<=high[X,Y]))
        need_count += len(need)
        for a in need:
            ys = up(int(a))
            num = int(pos[ys].sum())
            if num==0:
                cs = np.flatnonzero(pos & (X>=X[a]) & (Y>=Y[a]) & (Z>=Z[a]))
                c = cs[np.argmax(D[cs])]
                def signed(t): return tuple(i if i<=n else i-h for i in t)
                print("FOUND",n,*[signed(T[j]) for j in (a,b,c)],D[[a,b,c]],
                      [(signed(T[y]),D[y]) for y in ys if I[y]],flush=True)
                raise SystemExit
            unique += num==1

    deletion_stats = np.zeros(3,dtype=np.int64)
    if n<=9 and previous is not None:
        V0,Q0,up0 = previous
        valid = Q0>=0
        abs0 = np.minimum(V0,2*n-1-V0)
        for removed in range(1,n+1):
            abs1 = abs0+(abs0>=removed)
            lift = np.where(V0<n,abs1,h-abs1)
            emb = ix[tuple(lift)]
            # Independently predict every defect increment from the six
            # one-letter replacements involving just the newly inserted index.
            E = np.zeros_like(Q0)
            for k in range(3):
                for z in (removed,h-removed):
                    t = lift.copy()
                    t[k] = z
                    dst = ix[tuple(np.sort(t,axis=0))]
                    E += Q[np.ix_(dst,emb)]>=0
            inc = E-np.diag(E)[None,:]
            delta = Q[np.ix_(emb,emb)]-Q0
            assert np.array_equal(inc[valid],delta[valid]) and np.all(inc[valid]>=0)
            deletion_stats[:2] += [valid.sum(),(valid & (inc>0)).sum()]
            for a,big in enumerate(emb):
                used = set(map(int,abs1[:,a]))
                protected = any(all(j in used for j in range(min(i,removed)+1,max(i,removed)))
                                for i in used)
                if not protected:
                    # No nearest-unused index of the bottom was deleted.
                    assert set(emb[up0(a)])==set(up(int(big)))
                    deletion_stats[2] += 1
    print("n, zero bottoms with positive above, exactly one positive maximal neighbor:",
          n,need_count,unique,flush=True)
    return ((V,Q,up) if n<=9 else None), deletion_stats, need_count, unique

previous = None
stats = np.zeros(3,dtype=np.int64)
tot = np.zeros(2,dtype=np.int64)
for n in range(3,18):
    previous,ds,k,u = run(n,previous)
    stats += ds
    tot += [k,u]
print("rank-insertion checks (comparable pairs, strictly increased defect, protected-neighbor checks):",
      *map(int,stats))
print("ranks 3..19 including preceding runs, needed detection and uniquely detected:",
      *map(int,tot+1390+1664))
```
