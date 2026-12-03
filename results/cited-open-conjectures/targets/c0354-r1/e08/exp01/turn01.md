```python
from math import comb
from collections import Counter
from hashlib import sha256
from struct import pack
from time import monotonic
import numpy as np

def experiment(q):
    p, s, n = 2, 13, 15 + q
    def kat(m, t):
        r = m - (m-t) % 2
        return (1 << (m-r)) * sum(comb(r,j) for j in range((r+t)//2,r+1))
    benchmarks = [kat(m,p)*kat(n-m,q) for m in range(p,n-q+1)]
    P = max(benchmarks)

    # ID = (3*z+u)*(q+1)+v; bit 0 of z represents coordinate 3.
    h = [tuple((z & ((1<<j)-1)).bit_count() for j in range(s+1))
         for z in range(1<<s)]
    profiles = []
    for z,b in enumerate(h):
        H = max(2*x-j for j,x in enumerate(b))
        for u in range(p+1):
            for v in range(q+1):
                if H >= 2*u and H+s-2*b[-1] >= 2*v:
                    anchor = p-u+b[4] >= 4 and b[-1]-b[5]+v <= 4
                    profiles.append((z,u,v,comb(p,u)*comb(q,v),anchor))
    N = len(profiles)
    def pid(a):
        return (3*a[0]+a[1])*(q+1)+a[2]
    def direct(a,b):
        z,u,v = a[:3]
        zz,uu,vv = b[:3]
        H = max(x+y-j for j,(x,y) in enumerate(zip(h[z],h[zz])))
        return H >= u+uu and H+s-h[z][-1]-h[zz][-1] >= v+vv

    def bitset(x):
        return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

    def conflict_rows(V):
        b = np.array([h[a[0]] for a in V],dtype=np.int16)
        u = np.array([a[1] for a in V],dtype=np.int16)
        v = np.array([a[2] for a in V],dtype=np.int16)
        j = np.arange(s+1,dtype=np.int16)
        left = b-u[:,None]
        right_ones = b[:,[-1]]-b
        right = s-j-right_ones-v[:,None]
        L = [[bitset(left[:,k]>=t) for t in range(s+p+1)] for k in range(s+1)]
        R = [[bitset(right[:,k]>=t) for t in range(s+q+1)] for k in range(s+1)]
        lt = (j-b+u[:,None]).tolist()
        rt = (right_ones+v[:,None]).tolist()
        allbits = (1<<N)-1
        rows = []
        for i in range(N):
            ok = 0
            for k,(a,c) in enumerate(zip(lt[i],rt[i])):
                ok |= L[k][a] & R[k][c]
            assert (ok>>i)&1
            rows.append(allbits ^ ok)
        return rows

    V = sorted(profiles,key=lambda a:(not a[4],pid(a)))
    A = sum(a[4] for a in V)
    assert sum(a[3] for a in V[:A]) == P
    anch = (1<<A)-1
    rows = conflict_rows(V)
    assert not any(b & anch for b in rows[:A])
    # Supply/demand-weighted counts of partners available for a group.
    layers = [bitset(np.array([bool((a[3]>>k)&1) for a in V]))
              for k in range(max(a[3] for a in V).bit_length())]
    deg = {}
    for a,B in zip(V,rows):
        D = sum((B & layer).bit_count()<<k for k,layer in enumerate(layers))
        C = sum((B & anch & layer).bit_count()<<k for k,layer in enumerate(layers))
        deg[pid(a)] = (B.bit_count(),D,C)
    del rows
    print("case", (n,p,q), "product",P,"optimal split sizes",
          [p+i for i,x in enumerate(benchmarks) if x==P],
          "profiles",N,"anchors",A,"surviving masks",sum(a[3] for a in V),flush=True)

    for mode in range(5):
        def order(a):
            k = pid(a)
            d,e,c = deg[k]
            if mode==0: key = (d,k)
            elif mode==1: key = (e,k)
            elif mode==2: key = (e,k) if a[4] else (c,e,k)
            elif mode==3: key = (-e,k) if a[4] else (c,e,k)
            else: key = (d,-k) if a[4] else (c,d,-k)
            return (not a[4],key)
        V.sort(key=order)
        rows = conflict_rows(V)
        need = [a[3] for a in V]
        live = ((1<<N)-1)^anch
        cert = []
        for i in range(A):
            while need[i]:
                group = [i]
                pool = rows[i] & live
                while pool:
                    j = (pool & -pool).bit_length()-1
                    group.append(j)
                    pool &= rows[j]
                w = min(need[j] for j in group)
                for j in group:
                    need[j] -= w
                    if j>=A and not need[j]:
                        live ^= 1<<j
                cert.append((w,group))
        del rows
        remain = sum(need)
        # Verify directly, without using the bitset conflict implementation.
        coverage = [0]*N
        checks = 0
        digest = sha256()
        hist = Counter()
        for w,g in cert:
            assert w>0 and sum(V[i][4] for i in g)==1
            for j,i in enumerate(g):
                coverage[i] += w
                for other in g[:j]:
                    assert not direct(V[i],V[other])
                    checks += 1
            digest.update(pack("<"+"I"*(2+len(g)),w,len(g),*(pid(V[i]) for i in g)))
            hist[len(g)] += w
        assert all(c+r==a[3] for c,r,a in zip(coverage,need,V))
        assert sum(hist.values())==P
        print("mode",mode,"uncovered weight",remain,"uncovered profiles",live.bit_count(),
              "upper bound with residual singletons",P+remain,"records",len(cert),
              "direct pair checks",checks,"size histogram (weighted)",sorted(hist.items()),
              "sha256",digest.hexdigest(),flush=True)
        if not remain:
            break

for q in (3,4):
    experiment(q)
```
