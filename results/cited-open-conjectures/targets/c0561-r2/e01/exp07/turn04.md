```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

def sharp(n, d, deadline):
    k, N, bound = d+1, 1<<n, comb(n,d)
    target = bound-n+1
    layers = [[v for v in range(N) if v.bit_count()==j] for j in range(n+1)]
    idx = {v:i for L in layers for i,v in enumerate(L)}
    sizes = list(map(len,layers))
    probes = layers[k]
    rotations = {u:list(range(u+2,n)) for u in range(2,n-2)}

    @lru_cache(None)
    def seq(u,j):
        return sorted(layers[j],key=lambda x:((x>>u)|((x&((1<<u)-1))<<(n-u))))
    @lru_cache(None)
    def pref(u,j):
        p = [0]
        for x in seq(u,j): p.append(p[-1] | 1<<idx[x])
        return p
    @lru_cache(maxsize=240)
    def shadow(u,h,j):
        # Earliest containing h-set uses the first missing coordinates.
        pos = {v:i for i,v in enumerate(seq(u,h),1)}
        coords = [(v+u)%n for v in range(n)]
        birth, masks = {}, [0]*(sizes[h]+1)
        for x in layers[j]:
            y = x
            for z in coords:
                if y.bit_count()==h: break
                y |= 1<<z
            b = birth[x] = pos[y]
            masks[b] |= 1<<idx[x]
        for i in range(1,len(masks)): masks[i] |= masks[i-1]
        return birth,masks

    def explicit(h,j,r,u,v,a,b,c):
        F = []
        for o,t,z in ((0,h,a),(u,j,b),(v,r,c)):
            F.extend([x for x in seq(o,t)[:z] if all(x&y!=x for y in F)])
        return F
    def witness(F):
        return next((s for s in probes if len({s&x for x in F})==1<<k),None)

    # Rebuild a feasible three-rank starting point, not just a numerical floor.
    j = n-d
    base = (j+1,j,j-1,2,2+n-(j-1),1,bound-(n-j+1),1)
    F0 = explicit(*base)
    assert len(F0)==bound-n and witness(F0) is None
    assert all(x&y not in (x,y) for x,y in combinations(F0,2))
    best, params = len(F0),base

    # Small panel only PROVIDES positive witnesses; absence always gets an
    # exhaustive trace check at a leaf. r cyclic intervals plus scattered probes.
    panel = set()
    for step in (1,2,3,n-1):
        for shift in range(n):
            s = sum(1<<z for z in {(shift+step*i)%n for i in range(k)})
            if s.bit_count()==k: panel.add(s)
    width = (1<<k)+1
    startbits = sum(1<<(i*width) for i in range(len(panel)))
    endbits = startbits << (width-1)
    cv = [0]*N
    for i,s in enumerate(sorted(panel)):
        T = [0]
        for z in range(n):
            if s>>z&1: T += [x|1<<z for x in T]
        bits = {t:1<<(i*width+b) for b,t in enumerate(T)}
        for x in range(N): cv[x] |= bits[x&s]
    def positive(w): return bool((w+startbits)&endbits)
    tabs,hcov = [],[]
    for L in layers:
        tab,hs = [],[0]
        for off in range(0,len(L),6):
            row = [0]
            for x in L[off:off+6]:
                row += [z|cv[x] for z in row]
                hs.append(hs[-1]|cv[x])
            tab.append(row)
        tabs.append(tab)
        hcov.append(hs)
    @lru_cache(maxsize=16000)
    def coverage(j,mask):
        w = 0
        while mask:
            i = ((mask&-mask).bit_length()-1)//6
            part = mask>>(6*i)&63
            w |= tabs[j][i][part]
            mask ^= part<<(6*i)
        return w

    def firstcut(p,mask,t):
        lo,hi = 0,len(p)-1
        while hi-lo>1:
            m = (lo+hi)//2
            if (p[m]&mask).bit_count()>=t: hi=m
            else: lo=m
        return hi

    considered = eligible = boxes = fallback = valid = 0
    triples = [(h,j,r) for r,j,h in combinations(range(1,n),3)
               if max(sizes[t] for t in (h,j,r))>=target]
    triples.sort(key=lambda t:(t[0]-t[2],abs(2*t[1]-n),t))
    for h,j,r in triples:
        H,J,R = (sizes[t] for t in (h,j,r))
        # If the upper prefix already contains every h-set on [h+d],
        # a surviving r-set supplies the empty trace on a disjoint k-subset
        # of [h+d]; every nonempty trace there is supplied by the h-layer.
        Amax = min(H,comb(h+d,h)-1) if h>=k and h+d<=n else H
        bm,hm = shadow(0,h,j)
        br,hr = shadow(0,h,r)
        bh = np.array([br[x] for x in layers[r]])
        aa = np.arange(1,Amax+1,dtype=np.int16)[:,None]
        for u,vs in rotations.items():
            if monotonic()>deadline:
                print("TIME CUT",n,d,"next (h,j,r,u)",(h,j,r,u),"finished orders",considered,
                      "eligible (orders,a,b)",eligible,"best",best,params,flush=True)
                return False
            bj,jr = shadow(u,j,r)
            mid = (aa<np.array([bm[x] for x in seq(u,j)])).cumsum(axis=1,dtype=np.int16)
            hist = np.zeros((Amax+2,J+2),dtype=np.int16)
            np.add.at(hist,(np.minimum(bh,Amax+1),[bj[x] for x in layers[r]]),1)
            avail = hist[::-1,::-1].cumsum(0,dtype=np.int16).cumsum(1,dtype=np.int16)[::-1,::-1][2:,2:]
            need = np.maximum(1,target-aa-mid)
            ok = (mid>0)&(avail>=need)
            eligible += int(ok.sum())*len(vs)
            considered += len(vs)
            if not ok.any(): continue
            middle = pref(u,j)
            lower = {v:pref(v,r) for v in vs}
            fullr = (1<<R)-1

            def visit(a,A,b,B,vs):
                nonlocal boxes,fallback,valid,best,params
                sub = ok[a-1:A,b-1:B]
                rows = np.flatnonzero(sub.any(axis=1))
                if not len(rows): return
                cols = np.flatnonzero(sub.any(axis=0))
                t = int(np.min(need[a-1:A,b-1:B],where=sub,initial=R+1))
                A,a = a+int(rows[-1]),a+int(rows[0])
                B,b = b+int(cols[-1]),b+int(cols[0])
                w = hcov[h][a] | coverage(j,middle[b]&~hm[A])
                if positive(w):
                    boxes += len(vs)
                    return
                possible = fullr & ~(hr[a]|jr[b])
                common = fullr & ~(hr[A]|jr[B])
                remaining = []
                for v in vs:
                    p = lower[v]
                    c = firstcut(p,possible,t)
                    if positive(w | coverage(r,p[c]&common)):
                        boxes += 1
                    elif a!=A or b!=B:
                        remaining.append(v)
                    else:
                        fallback += 1
                        args = (h,j,r,u,v,a,b)
                        F = explicit(*args,c)
                        assert len(F)>=target and len({x.bit_count() for x in F})==3
                        if witness(F) is None:
                            valid += 1
                            lo,hi = c,R+1
                            while hi-lo>1:
                                m = (hi+lo)//2
                                if witness(explicit(*args,m)) is None: lo=m
                                else: hi=m
                            F = explicit(*args,lo)
                            if len(F)>best:
                                assert all(x&y not in (x,y) for x,y in combinations(F,2))
                                best,params = len(F),(*args,lo)
                                print("NEW BEST",n,d,best,params,flush=True)
                if remaining:
                    if A-a>=B-b:
                        m=(a+A)//2
                        visit(a,m,b,B,remaining); visit(m+1,A,b,B,remaining)
                    else:
                        m=(b+B)//2
                        visit(a,A,b,m,remaining); visit(a,A,m+1,B,remaining)
            visit(1,Amax,1,J,vs)
    print("SHARP all cyclic unrestricted cuts",n,d,"target",target,"best,excess",best,best-bound,
          "params (h,j,r,u,v,a,b,c)",params,"rank/order cases",considered,
          "eligible (orders,a,b) after cap",eligible,"positive boxes",boxes,
          "exhaustive leaves",fallback,"valid leaves >=target",valid,flush=True)
    return True

end = monotonic()+272
for n,d in [(10,4),(11,4),(12,4),(12,5),(13,4),(13,5),(14,6),(14,5),(14,4),(15,6)]:
    if monotonic()>end or not sharp(n,d,end): break
```
