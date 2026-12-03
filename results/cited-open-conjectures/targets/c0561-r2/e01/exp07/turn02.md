```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod
import numpy as np

def cyclic_scan(n,d):
    k, bound = d+1, comb(n,d)
    stats = [0,0,0]  # three occupied ranks; over bound; VC-valid and over bound
    best = balanced = close = None

    for x in range(1,n-3):
        for y in range(1,n-2-x):
            z = n-2-x-y
            m = (x,1,y,1,z)
            profiles = list(product(*(range(v+1) for v in m)))
            rank = list(map(sum,profiles))
            weight = [prod(comb(a,b) for a,b in zip(m,f)) for f in profiles]
            p = np.array(profiles,dtype=np.int16)
            byrank = [[i for i,j in enumerate(rank) if j==a] for a in range(n+1)]
            def bits(b):
                return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
            down = [bits(np.all(p <= f,axis=1)) for f in p]

            # One lane per probe profile s: one bit per trace profile, then a carry bit.
            ts, tops, starts, ends, lanes = [], [], 0, 0, []
            for i in byrank[k]:
                s = profiles[i]
                traces = list(product(*(range(v+1) for v in s)))
                off = len(ts)
                starts |= 1 << off
                ts.extend(traces)
                tops.extend(tuple(v+a-b for v,a,b in zip(t,m,s)) for t in traces)
                lanes.append((s,off,traces))
                ends |= 1 << len(ts)
                ts.append((n+1,)*5)
                tops.append((-1,)*5)
            tlo,thi = np.array(ts), np.array(tops)
            cover = [bits(np.all((tlo<=f)&(f<=thi),axis=1)) for f in p]

            @lru_cache(maxsize=50000)
            def payload(mask):
                if not mask:
                    return 0,0
                low = mask & -mask
                i = low.bit_length()-1
                w,c = payload(mask ^ low)
                return w+weight[i],c|cover[i]

            # Orders are the cyclic rotations of (X,p),(Y,q),(Z).
            # Use EVERY colex cutoff that does not split an orbit in these five groups.
            def allcuts(order):
                loc = {}
                pos = 0
                for j in order:
                    loc[j] = pos
                    pos += m[j]
                extrema = []
                for f in profiles:
                    mn = sum(((1<<v)-1)<<loc[j] for j,v in enumerate(f))
                    mx = sum(((1<<v)-1)<<(loc[j]+m[j]-v) for j,v in enumerate(f))
                    extrema.append((mn,mx))
                result = {}
                for j in range(1,n):
                    seq = sorted(byrank[j],key=lambda i:extrema[i][0])
                    vals = []
                    mask = shadow = far = mass = 0
                    for a,i in enumerate(seq):
                        mask |= 1<<i
                        shadow |= down[i]
                        mass += weight[i]
                        far = max(far,extrema[i][1])
                        if a+1 == len(seq) or far < extrema[seq[a+1]][0]:
                            vals.append((mask,shadow,mass))
                    result[j] = vals
                return result
            H,M,L = [allcuts(o) for o in [(0,1,2,3,4),(2,3,4,0,1),(4,0,1,2,3)]]
            for r,j,h in combinations(range(1,n),3):
                for hm,hs,hcut in H[h]:
                    wh,ch = payload(hm)
                    for mm,ms,mcut in M[j]:
                        mid = mm & ~hs
                        if not mid:
                            continue
                        wm,cm = payload(mid)
                        blocked = hs|ms
                        base = ch|cm
                        for lm,_,lcut in L[r]:
                            low = lm & ~blocked
                            if not low:
                                continue
                            wl,cl = payload(low)
                            size = wh+wm+wl
                            sh = ((base|cl)+starts)&ends
                            stats[0] += 1
                            stats[1] += size>bound
                            stats[2] += size>bound and not sh
                            score = (size,min(wh,wm,wl))
                            normal = not sh and (best is None or score>best[0])
                            even = not sh and 20*min(wh,wm,wl)>=bound and (balanced is None or score>balanced[0])
                            near = False
                            if sh and size>bound:
                                ns = sh.bit_count()
                                if close is None or -ns >= close[0][0]:
                                    sc = (-ns,size)
                                    near = close is None or sc>close[0]
                            if normal or even or near:
                                record = (m,(h,j,r),(hcut,mcut,lcut),(wh,wm,wl))
                                if normal: best = score,record
                                if even: balanced = score,record
                                if near: close = sc,record
                                if size>bound and not sh:
                                    print("POTENTIAL COUNTEREXAMPLE",n,d,record,flush=True)
            payload.cache_clear()

    print("CYCLIC",n,d,"bound",bound,"counts",stats,"best",best,
          "balanced",balanced,"over_with_fewest_shattered_types",close,flush=True)

    def verify(result,detail):
        if not result:
            return
        m,ranks,cuts,sizes = result[1]
        groups = []
        off = 0
        for a in m:
            groups.append(((1<<a)-1)<<off)
            off += a
        def profile(a):
            return tuple((a&b).bit_count() for b in groups)
        orders = [(0,1,2,3,4),(2,3,4,0,1),(4,0,1,2,3)]
        F = []
        for rank,cut,order in zip(ranks,cuts,orders):
            coords = [i for j in order for i in range(n) if groups[j]>>i&1]
            def key(a):
                return sum((a>>b&1)<<i for i,b in enumerate(coords))
            prefix = sorted((a for a in range(1<<n) if a.bit_count()==rank),key=key)[:cut]
            F.extend([a for a in prefix if all(a&b!=a for b in F)])
        assert tuple(sum(a.bit_count()==r for a in F) for r in ranks)==sizes
        assert all(a==b or (a&b!=a and a&b!=b) for a,b in combinations(F,2))
        probes = {}
        for s in range(1<<n):
            if s.bit_count()==k:
                traces = {a&s for a in F}
                if len(traces)==1<<k:
                    miss = None
                else:
                    present = {profile(t) for t in traces}
                    miss = next(t for t in product(*(range(v+1) for v in profile(s))) if t not in present)
                assert profile(s) not in probes or probes[profile(s)]==miss
                probes[profile(s)] = miss
        sh = [s for s,t in probes.items() if t is None]
        if result is close:
            assert len(sh)==-result[0][0]
        else:
            assert not sh
        if detail:
            print("surviving rank profiles:",[sorted({profile(a) for a in F if a.bit_count()==r}) for r in ranks])
            alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+/"
            def encode(s,t):
                if t is None: return "*"
                i = 0
                for v,w in zip(s,t): i=i*(v+1)+w
                return alphabet[i]
            print("missing trace indices, lexicographic s then mixed radix (s_i+1); * = shattered:",
                  "".join(encode(s,probes[s]) for s in sorted(probes)),flush=True)
    verify(best,n==10)
    verify(balanced,False)
    verify(close,n==10)

for args in [(10,4),(11,4),(12,4),(12,5)]:
    cyclic_scan(*args)
```
