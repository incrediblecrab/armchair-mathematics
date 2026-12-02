```python
from functools import cache
from itertools import accumulate
from math import comb
from fractions import Fraction
from time import monotonic

def sweep(w):
    k, stride = w-1, w+1
    n = 1 << k
    bits = 112
    B = 1 << bits
    mask = B-1
    choose = [[comb(i,j) for j in range(i+1)] for i in range(w*(w+1)//2+1)]
    parts = [tuple(j+1 for j in reversed(range(k)) if m >> j & 1) for m in range(n)]
    def diagram(p):
        return sum(((1 << a)-1) << (i*stride+i) for i,a in enumerate(p))
    inner = [diagram(p) for p in parts]
    units = sum(1 << (stride*i) for i in range(w))
    guard = units << w
    pad = guard-units
    def neighbors(m, up):
        diffs = []
        if up and k and not (m & 1):
            diffs.append(1)
        for j in range(k):
            if not (m >> j & 1):
                continue
            if up:
                if j+1 < k and not (m >> (j+1) & 1):
                    diffs.append(1 << j)
            elif not j or not (m >> (j-1) & 1):
                diffs.append(-(1 << max(j-1,0)))
        even, odd = [m], []
        for a in diffs:
            even, odd = even+[x+a for x in odd], odd+[x+a for x in even]
        return odd, even[1:]
    up = [neighbors(m, True) for m in range(n)]
    def coefficients(v):
        a = []
        while v:
            c = v & mask
            if c >= B//2:
                c -= B
            a.append(c)
            v = (v-c) >> bits
        return a
    def reduced(a):
        if not a:
            return ()
        a = a[next(i for i,c in enumerate(a) if c):]
        while len(a)>1 and sum(a)==0:
            a = list(accumulate(a))[:-1]
        return tuple(a)
    @cache
    def residual_sign(a):
        d = len(a)-1
        if all(sum(choose[d-i][j-i]*a[i] for i in range(j+1)) >= 0
               for j in range(d+1)):
            return False, None
        import sympy as sp
        x = sp.Symbol("x")
        f = sp.Poly.from_list(list(reversed(a)),x,domain=sp.ZZ)
        g = f.sqf_part()
        assert g.eval(0) and g.eval(1)
        den = 16
        while True:
            iv = [item for item,_ in g.intervals(inf=0,sup=1,eps=sp.Rational(1,den))]
            gaps = list(zip([sp.S.Zero]+[b for _,b in iv], [a for a,_ in iv]+[sp.S.One]))
            if all(l<r for l,r in gaps):
                break
            den *= 4
        for l,r in gaps:
            t = (l+r)/2
            if f.eval(t)<0:
                return True, Fraction(int(t.p),int(t.q))
        return True, None
    @cache
    def sign(v):
        a = coefficients(v)
        # Inductive no-carry check: each side uses <2^w smaller kernels,
        # and a coefficient of K combines at most three such sums.
        assert all(abs(c) < (1 << (bits-w-4)) for c in a)
        return residual_sign(reduced(a))
    db = []
    zeros = [0]*3
    isolated = [0]*3
    neg = [0]*3
    best = [None]*3
    count = 0
    for v,tail in enumerate(parts):
        la = (w,)+tail
        lam = diagram(la)
        prevpos,prevneg = neighbors(v,False)
        plus,minus = [db[h] for h in prevpos],[db[h] for h in prevneg]
        row = [0]*n
        db.append(row)
        for u in range(n-1,-1,-1):
            mu = parts[u]
            if tail and len(la)==len(mu) and la[-1]==mu[-1]:
                row[u] = db[v & (v-1)][u & (u-1)]
                continue
            if inner[u] & ~lam:
                continue
            p = lam ^ inner[u]
            if (((p+pad)&guard) >> stride) != (((p & (p >> stride))+pad)&guard):
                continue
            count += 1
            if p == 1 << k:
                row[u] = 1
                continue
            pos,minusidx = up[u]
            lo = sum(map(row.__getitem__,pos))-sum(map(row.__getitem__,minusidx))
            hi = sum(r[u] for r in plus)-sum(r[u] for r in minus)
            h = hi+((lo-hi)<<bits)
            row[u] = h
            for j,f in enumerate((lo,hi,h)):
                zeros[j] += not f
                rt,t = sign(f)
                isolated[j] += rt
                if t is not None:
                    neg[j] += 1
                    key = (p.bit_count(),la,mu)
                    if best[j] is None or key < best[j][0]:
                        best[j] = (key,t,u,v,coefficients(f))
    print("width",w,"cores",count,"(min,max,K) zero",zeros,"root tests",isolated,
          "negative",neg,"distinct polynomials",sign.cache_info().currsize,flush=True)
    for j,item in enumerate(best):
        if item is None:
            continue
        key,t,u,v,a = item
        def at(a):
            return sum(c*t**i for i,c in enumerate(a))
        print("smallest",j,key,"x",t,"value",at(a),"coeffs",a,
              "K coeffs",coefficients(db[v][u]),flush=True)
        if j<2:
            for s,indices in zip((1,-1), up[u] if j==0 else neighbors(v,False)):
                for z in indices:
                    change = (inner[z]^inner[u]) if j==0 else (
                        diagram((w,)+parts[z]) ^ diagram((w,)+parts[v]))
                    cells = [(1+i,1+b) for i in range(w) for b in range(w)
                             if (change >> (stride*i+b)) & 1]
                    value = db[v][z] if j==0 else db[z][u]
                    if (change & (diagram(key[1]) ^ diagram(key[2]))) == change:
                        print("deletion",cells,"sign",s,"child value",at(coefficients(value)),flush=True)
    sign.cache_clear()
    residual_sign.cache_clear()

for width in (7,8,9,10,11,12):
    start = monotonic()
    sweep(width)
    print("seconds",width,round(monotonic()-start,2),flush=True)
```
