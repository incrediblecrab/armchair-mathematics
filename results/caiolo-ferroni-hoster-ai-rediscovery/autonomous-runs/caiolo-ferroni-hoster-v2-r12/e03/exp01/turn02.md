```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import ceil, floor, prod
import numpy as np

def flag_check():
    # Independent route: count flags for Theorem 4.9, without using C or H.
    # In a flag, a jump of j skips j-1 ranks. A stable subset of these
    # ranks has independence polynomial I_{j-1}; the last jump excludes
    # rank r-1. The sign is flag-h inclusion-exclusion.
    K, bits = 12, 160
    u = 1 << bits
    I = [1, 1-u]
    for j in range(2, 17):
        I.append(I[-1] - u*I[-2])
    A = [0] + [(-1)**(j-1)*I[j-1] for j in range(1,17)]
    B = [0] + [(-1)**(j-1)*I[max(0,j-2)] for j in range(1,17)]

    def subs(m):
        v = m
        while True:
            yield v
            if not v:
                return
            v = (v-1) & m

    full = [(1 << ((1 << t)-1))-1 for t in range(5)]
    span = [0]*(full[4]+1)
    for m in range(1,len(span)):
        bit = m & -m
        a, v = bit.bit_length(), span[m^bit]
        if v & bit:
            span[m] = v
        else:
            w = v | bit
            while v:
                h = v & -v
                w |= 1 << ((h.bit_length() ^ a)-1)
                v ^= h
            span[m] = w

    spaces = [[] for _ in range(5)]
    for m in range(len(span)):
        if span[m] != m:
            continue
        coords = (0,)
        for a in range(1,16):
            if (m >> (a-1)) & 1 and a not in coords:
                coords += tuple(a ^ b for b in coords)
        d = len(coords).bit_length()-1
        for t in range(5):
            if m <= full[t]:
                spaces[t].append((m,d,coords))

    @cache
    def restrict(m, coords):
        return sum(1 << (i-1) for i,a in enumerate(coords[1:],1)
                   if m & (1 << (a-1)))

    # No isomorphism reduction at all in projection dimensions < 4.
    types = []
    for t in range(4):
        for a in range(full[t]+1):
            for b in subs(full[t]^a):
                if span[a|b] == full[t]:
                    types.append((t,a,b))

    bases = [(0,)]
    for _ in range(4):
        bases = [v + tuple(a^b for b in v)
                 for v in bases for a in range(1,16) if a not in v]
    perm = np.array(bases, dtype=np.uint16)[:,1:]
    images = np.left_shift(np.ones_like(perm), perm-1)
    def table(images):
        n,w = images.shape
        a = np.zeros((1<<w,n),dtype=np.uint16)
        for i in range(w):
            p = 1<<i
            a[p:p*2] = a[:p] | images[:,i]
        return a
    lo,hi = table(images[:,:7]),table(images[:,7:])
    seen = np.zeros(full[4]+1,dtype=bool)
    thinrep = {}
    labelled = 0
    for a in range(1,full[4]+1):
        if seen[a]:
            continue
        orb = lo[a&127] | hi[a>>7]
        vals = np.unique(orb)
        seen[vals] = True
        stab = np.flatnonzero(orb == a)
        rep = np.full(full[4]+1,-1,dtype=np.int32)
        thinrep[a] = rep
        for b in subs(full[4]^a):
            if rep[b] >= 0:
                continue
            bs = np.unique(lo[b&127,stab] | hi[b>>7,stab])
            rep[bs] = b
            if span[a|b] == full[4]:
                types.append((4,a,b))
                if b:
                    labelled += len(vals)*len(bs)

    @cache
    def gb(n,p):
        return 1 if p in (0,n) else gb(n-1,p-1) + (1<<p)*gb(n-1,p)
    weights = {(k,p,l):gb(k,p)*prod((1<<(k-p))-(1<<j) for j in range(l))
               for k in range(K+1) for p in range(k+1) for l in range(5)}
    aug, polys = {}, {}
    same_session = all(n in globals() for n in ('geoms','H','gamma'))
    comparisons = 0
    for key in sorted(types,key=lambda x:(x[0],x[2].bit_count())):
        t,a,b = key
        row = aug[key] = [0]*(K+1)
        if not t:
            row[0] = 1
            continue
        groups = defaultdict(Counter)
        for _,d,v in spaces[t]:
            aa, bb = restrict(a,v), restrict(b,v)
            for D,e,_ in spaces[d]:
                c = bb & D
                if span[aa|c] != full[d]:
                    continue
                if d == 4:
                    c = int(thinrep[aa][c])
                groups[d,d-e][d,aa,c] += 1
        km = K if a else 0
        terms = []
        for (d,l),cnt in groups.items():
            nself = cnt.pop(key,0)
            rows = [(n,aug[j]) for j,n in cnt.items()]
            vals = [sum(n*v[p] for n,v in rows) for p in range(km+1)]
            terms.append((d,l,nself,vals))
        for k in range(km+1):
            r = k+t
            totals = [0]*(r+1)
            for d,l,nself,vals in terms:
                for p in range(k-l+1):
                    jump = r-d-p
                    if jump:
                        totals[jump] += weights[k,p,l]*(vals[p]+nself*row[p])
            row[k] = sum(v*A[j] for j,v in enumerate(totals))
            if t == 4 and b and k >= 4:
                g = sum(v*B[j] for j,v in enumerate(totals))
                d = (r-1)//2
                # Every gamma coefficient is bounded by the number of ambient
                # complete flags, prod(2**j-1, j=1..16) < 2**136.
                q = tuple((g >> (j*bits)) & (u-1) for j in range(d+1))
                assert (g >> ((d+1)*bits)) == 0 and min(q)>0
                polys[k,a,b] = q
                if same_session:
                    assert q == gamma(H[geoms[4].cid(a,b),k])
                    comparisons += 1

    print("flag-h polynomials computed:",len(polys),"labelled masks per s:",labelled,
          "direct comparisons with previous interpreter state:",comparisons)
    def evalsign(q,cut):
        p,m = cut.numerator,cut.denominator
        v,mp = q[0],1
        for c in q[1:]:
            mp *= m
            v = p*v + mp*c
        return (v>0)-(v<0)

    # Floating point only proposes common rational cuts; acceptance is exact.
    for k in range(4,13):
        qs = {q for (s,a,b),q in polys.items() if s==k}
        roots = np.array([np.sort(np.roots(np.array(q,dtype=float)).real) for q in qs])
        d = roots.shape[1]
        cuts = []
        for i in range(d-1):
            left,right = max(roots[:,i]),min(roots[:,i+1])
            cut = None
            if left < right:
                for m in range(1,4097):
                    l,h = floor(left*m)+1,ceil(right*m)-1
                    if l <= h:
                        cut = Fraction(max(l,min(h,round((left+right)*m/2))),m)
                        break
            if cut is not None and not all(evalsign(q,cut)==(-1)**(d-i-1) for q in qs):
                cut = None
            cuts.append(str(cut) if cut is not None else "no verified common cut")
        print("s",k,"distinct",len(qs),"interior cuts",cuts,
              "min Q(0)",min(q[-1] for q in qs))
    expected = (1083895470,30194568002,141688930244,133712922886,12694919684)
    example = polys[5,0x8b,int(thinrep[0x8b][0x334])]
    assert example == expected
    print("independent flag-h example s=5, 0x8b/0x334:",example)

flag_check()
```
