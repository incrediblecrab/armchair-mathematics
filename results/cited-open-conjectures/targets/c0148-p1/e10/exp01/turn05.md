```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, prod
from time import monotonic
import sympy as sp

def parts(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for p in parts(n-a, a):
            yield (a,) + p

def near(v, R):
    top = v + (0,)*R
    out = []
    def visit(i, debt, left, cap, w, h):
        if i >= len(v) and debt == 0:
            out.append((R-left, w, h))
            return
        if i == len(top):
            return
        z = top[i] + debt
        for g in range(max(0, z-cap), min(z-1, left)+1):
            visit(i+1, g, left-g, z-g, w+(z-g,), h+(g,))
    visit(0, 0, R, v[0], (), ())
    return sorted(out)

@cache
def block_perms(h):
    m = len(h)+1
    out = []
    for p in permutations(range(m)):
        debt = 0
        for i,k in enumerate(p[:-1]):
            debt += k-i
            if debt > h[i]:
                break
        else:
            sign = (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
            out.append((sign, tuple((i,k) for i,k in enumerate(p) if i!=k)))
    return out

@cache
def moves(h):
    groups = []
    i = 0
    while i < len(h):
        if not h[i]:
            i += 1
            continue
        j = i+1
        while j < len(h) and h[j]:
            j += 1
        groups.append([(s, tuple((i+a,i+b) for a,b in p))
                       for s,p in block_perms(h[i:j])])
        i = j
    return tuple((prod(s for s,_ in pp), tuple(ij for _,p in pp for ij in p))
                 for pp in product(*groups) if any(p for _,p in pp))

def solve(v, d, witness=None, R=5):
    n = sum(v)
    S = d*(n+sum(i*a for i,a in enumerate(v)))
    targets = near(v, R)
    cells = [(j, a-j-1, sum(y>j for y in v[i+1:]))
             for i,a in enumerate(v) for j in range(a)]
    # Bound on the absolute coefficient sum, using (13) and the alternant.
    bound = prod(max(d, abs(a+1-d*(l+1))) if j else d for j,a,l in cells)
    bound *= max(factorial(n)//prod(factorial(a) for a in w) for _,w,_ in targets)
    bound *= factorial(R+1)
    bits = 8*((bound.bit_length()+9)//8)
    base, mask = 1<<bits, (1<<bits)-1
    D, shift = 1, S
    for _,a,l in cells:
        r = d*(l+1)-a
        assert r > 0
        D *= ((1<<(bits*r))-1)//mask
        shift -= r
    mon = {v: D<<(bits*shift)}
    counts = Counter()
    certified = None
    for dist,w,h in targets:
        if not dist:
            continue
        terms = Counter()
        for i,a in enumerate(w):
            b = v[i] if i<len(v) else 0
            if a!=b:
                terms[b+d*i] += 1
                terms[a+d*i] -= 1
        terms = {k:c for k,c in terms.items() if c}
        assert terms, (v,w,d)
        vden = min(terms)
        den = sum(c<<(bits*(k-vden)) for k,c in terms.items())
        rhs = off = 0
        for s,p in moves(h):
            a = list(w)
            for i,k in p:
                a[i] += k-i
            if min(a)<0:
                continue
            key = tuple(sorted(filter(None,a), reverse=True))
            if key not in mon:
                continue
            z = s*mon[key]
            off += z
            ch = Counter()
            for i,k in p:
                ch[a[i]+d*k] += 1
                ch[w[i]+d*i] -= 1
            rhs += sum((c*z)<<(bits*k) for k,c in ch.items() if c)
        val, rem = divmod(rhs, den<<(bits*vden))
        assert not rem, (v,w,d)
        mon[w] = val-off
        counts[dist,bool(val)] += 1
        u = bits//8
        data = val.to_bytes((val.bit_length()+7)//8, 'little') if val>=0 else b''
        suspect = val<0 or max(data[u-1::u], default=0)>=128
        if suspect or w==witness:
            cs, y = [], val
            while y:
                c = y & mask
                if c>=base//2:
                    c -= base
                if c<0:
                    print("NEGATIVE LAURENT COEFFICIENT", v,w,d,len(cs)-S,c,flush=True)
                    raise SystemExit
                cs.append(c)
                y = (y-c)//base
            if w==witness:
                certified = [(i-S,c) for i,c in enumerate(cs) if c]
            assert not suspect
    return counts, certified

assert solve((4,2,1),2,(3,2,2))[1] == list(zip(
    range(-17,-4), (1,8,32,84,160,232,262,232,160,84,32,8,1)))

by_d = {d:Counter() for d in (1,2,3)}
nreps = Counter()
for n in range(23,31):
    start = monotonic()
    P = [v for v in parts(n,n) if len(v)>=4 and v[0]>=5]
    summary = []
    for d in (1,2,3):
        counts, cnt = Counter(), 0
        for v in P:
            if max(a-b for a,b in zip(v,v[1:]+(0,)))>d:
                continue
            c,_ = solve(v,d)
            counts.update(c)
            cnt += 1
        by_d[d].update(counts)
        nreps[d] += cnt
        summary.append((d,cnt,sum(counts[i,False] for i in range(1,6)),
                        sum(counts[i,True] for i in range(1,6))))
    print("n; (d, representatives, zero, nonzero); seconds:",
          n,summary,round(monotonic()-start,2),flush=True)

for d,c in by_d.items():
    print("TOTAL d,reps,zeros-by-distance,nonzeros-by-distance:",
          d,nreps[d],[c[i,False] for i in range(1,6)],
          [c[i,True] for i in range(1,6)],flush=True)

q = sp.symbols("q")
for v,d,w in [((6,5,4,3,2,1,1,1),1,(5,5,4,3,2,2,1,1)),
              ((8,7,6,4,3,2),3,(7,7,6,4,3,3))]:
    z = solve(v,d,w)[1]
    lo = z[0][0]
    f = sp.Poly.from_dict({(i-lo,):c for i,c in z},q)
    print("EXACT BENCHMARK v,d,w; q-shift; factorization:",
          v,d,w,lo,sp.factor_list(f.as_expr()),flush=True)
```
