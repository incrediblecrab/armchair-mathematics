```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb

def schur_monomials(r, targets):
    k, n = r + 2, 7*r
    # Each determinant summand has coefficient l1 norm <= 2^(12k).
    stride = (12*k + 5 + 7)//8
    bits = 8*stride
    E = [1] + [0]*k
    for j in range(k):
        for i in range(j+1, 0, -1):
            E[i] += E[i-1] << (bits*j)
    G = [e >> (bits*comb(i, 2)) for i, e in enumerate(E)]

    @cache
    def factor(a, b, c):
        return G[a]*G[b]*G[c], bits*(comb(a,2)+comb(b,2)+comb(c,2))

    packed = dict.fromkeys(targets, 0)
    for p in permutations(range(4)):
        h = [x-i+p[i] for i,x in enumerate((3*r,2*r,r,r))]
        sign = (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        amax = [min(k,m) for m in h]
        cmin = [max(0,m-2*k) for m in h]
        A, C = sum(amax), sum(cmin)
        da = A - min(t[0] for t in targets)
        dc = max(t[2] for t in targets) - C
        if min(da,dc) < 0:
            continue
        states = {(0,0): 1}
        for m, am, cm in zip(h, amax, cmin):
            nxt = {}
            for x in range(min(am,da)+1):
                a = am-x
                for z in range(dc+1):
                    c = cm+z
                    b = m-a-c
                    if not (0 <= b <= k and c <= k):
                        continue
                    f, shift = factor(a,b,c)
                    for (i,j), v in states.items():
                        key = i+x, j+z
                        if key[0]<=da and key[1]<=dc:
                            nxt[key] = nxt.get(key,0) + ((v*f) << shift)
            states = nxt
        for t in targets:
            packed[t] += sign*states.get((A-t[0],t[2]-C),0)
    result = {}
    for t, value in packed.items():
        raw = value.to_bytes(stride*(n*(k-1)+1),'little')
        result[t] = [int.from_bytes(raw[i:i+stride],'little')
                     for i in range(0,len(raw),stride)]
    return result

def strip(inner, outer, k):
    # Exponent multiplicities of (1-q^e) in branching weight (22).
    f = Counter()
    for i, row in enumerate(inner):
        if row == outer[i]:
            continue
        for j in range(1,row+1):
            l = sum(x>=j for x in inner[i+1:])
            L = sum(x>=j for x in outer[i+1:])
            if l != L:
                continue
            a, A = row-j, outer[i]-j
            f[a+k*(l+1)] += 1
            f[A+1+k*L] += 1
            f[a+1+k*l] -= 1
            f[A+k*(L+1)] -= 1
    return f

def weighted(p, f):
    p = p.copy()
    for e, v in f.items():
        assert e > 0
        if e >= len(p):
            continue
        for _ in range(max(0,v)):
            p[e:] = [x-y for x,y in zip(p[e:],p)]
        for _ in range(max(0,-v)):
            for i in range(e,len(p)):
                p[i] += p[i-e]
    return p

def run(r):
    k, n = r+2, 7*r
    mu = (4*r-1,2*r+4,r-3)
    I = sorted(((a,n-a-c,c) for a in range(mu[0],4*r+5)
                for c in (r-4,r-3) if a>=n-a-c>=c), reverse=True)
    sm = schur_monomials(r,I)
    D, H = 0, Counter()
    for i,row in enumerate(mu):
        for j in range(1,row+1):
            a, l = row-j, sum(x>=j for x in mu[i+1:])
            D += a+k*(l+1)-1
            H[a+1+k*l] += 1
            H[1] -= 1
    size = D+10
    coord = {}
    for t in I:
        x,y,z = t
        v = (sm[t]+[0]*size)[:size]
        for s,w in coord.items():
            if s[0]<x or s[2]>z:
                continue
            for u in range(max(x,s[1]),s[0]+1):
                b = x+y-u
                if not (s[2]<=b<=min(s[1],x)):
                    continue
                mid = (u,b,0)
                f = strip((x,0,0),mid,k)
                f.update(strip(mid,s,k))
                term = weighted(w,f)
                v = [a-b for a,b in zip(v,term)]
        coord[t] = v
    out = weighted(coord[mu],H)
    assert not any(out[D+1:]), (r,'tail')
    out = out[:D+1]
    assert out == out[::-1], (r,'reciprocity')
    support = [i for i,v in enumerate(out) if v]
    if not support:
        print(r, 'identically zero', flush=True)
        return
    lo, hi = support[0], support[-1]
    half = out[:D//2+1]
    neg = [(i,v) for i,v in enumerate(half) if v<0]
    print('r,k,D,interval_size=',(r,k,D,len(I)),
          'support=',(lo,hi),'holes=',hi-lo+1-len(support),
          'initial=',out[lo:lo+5],
          'half_counts(+/0/-)=',(sum(v>0 for v in half),half.count(0),len(neg)),
          'decreases_to_mid=',sum(a>b for a,b in zip(half,half[1:])),
          'first_negative=',neg[:1],
          'midpoint_coefficient=',half[-1] if r==4 else '(omitted)',flush=True)

for r in range(4,13):
    run(r)
```
