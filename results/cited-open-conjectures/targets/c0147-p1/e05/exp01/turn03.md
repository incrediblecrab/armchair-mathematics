```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from time import monotonic

# Resolve the six separate determinant contributions at the first positive
# degree, where cancellation can be measured against the exact surviving 1.
r, n, T = 12, 36, 18
perms = list(permutations(range(3)))
signs = [(-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
         for p in perms]

# Each elementary triple product has Schur coefficients K_{nu',d} <= 3^n.
# There are <= 2^n shapes. By monomial positivity and alternant extraction
# in n variables, each normalized Schur coefficient in each degree has
# absolute value <= normalized J_mu(1^n) at q=1 <= (3n)^n.
B = 1 << 512
assert 2*(18*n)**n < B
mask = (1 << (512*(T+1))) - 1

def apply(x, num, den):
    for e in num:
        x = (x - (x << (512*e))) & mask
    for e in den:
        while e <= T:
            x = (x + (x << (512*e))) & mask
            e *= 2
    return x

def factors(ex):
    return (tuple(e for e in ex.elements() if e <= T),
            tuple(e for e in (-ex).elements() if e <= T))

def digits(x):
    out = []
    for d in range(T+1):
        a = x & (B-1)
        if 2*a >= B:
            a -= B
        out.append(a)
        x = (x-a) >> 512
    return out

def resolve(off):
    start = monotonic()
    L = (r+off, r, r-off)
    h = L[0]

    @cache
    def edges(u,d):
        lo = u+(0,)
        caps = tuple(x-y for x,y in zip((h,)+u,lo))
        def grow(j,t,v):
            if j == len(lo):
                if not t:
                    yield v
                return
            for b in range(max(0,t-sum(caps[j+1:])),min(t,caps[j])+1):
                yield from grow(j+1,t-b,v+(lo[j]+b,))
        result = []
        for v in grow(0,d,()):
            ex = Counter()
            for c,old in enumerate(u):
                delta = v[c]-old
                if delta:
                    for j in range(c,len(u)):
                        for row in range(v[j+1]+1,u[j]+1):
                            A = j-c+1+2*(old-row)
                            Z = A+2*delta
                            ex[Z+1] += 1
                            ex[A] += 1
                            ex[Z] -= 1
                            ex[A+1] -= 1
            result.append((v,*factors(ex)))
        return result

    @cache
    def hook(v):
        ex = Counter()
        for j,hj in enumerate(v):
            for i in range(hj):
                A = 1+2*(hj-i-1)+sum(b>i for b in v[j+1:])
                ex[A] += 1
        ex[1] -= n
        return factors(ex)

    @cache
    def raw(ds):
        weights = defaultdict(int)
        for a in product(*(range(d+1) for d in ds)):
            if sum(a) <= T:
                key = tuple(sorted((*a,*(d-x for d,x in zip(ds,a))),reverse=True))
                weights[key] += 1 << (512*sum(a))
        layer = {key:{():w} for key,w in weights.items()}
        for s in range(6):
            nxt = defaultdict(dict)
            for key,states in layer.items():
                dest = nxt[key[1:]]
                for u,x in states.items():
                    for v,num,den in edges(u,key[0]):
                        dest[v] = (dest.get(v,0)+apply(x,num,den)) & mask
            layer = nxt
        return {v:digits(apply(w,*hook(v))) for v,w in layer[()].items()}

    tables = [raw(tuple(sorted(L[i]-i+p[i] for i in range(3)))) for p in perms]
    best = None
    nonzero = 0
    blank = [0]*(T+1)
    for v in set().union(*(s.keys() for s in tables)):
        rows = [s.get(v,blank) for s in tables]
        net = [sum(a*b for a,b in zip(signs,vec)) for vec in zip(*rows)]
        assert min(net) >= 0
        if not any(net):
            continue
        nonzero += 1
        d = next(i for i,c in enumerate(net) if c)
        if d and net[d] == 1:
            six = tuple(sgn*row[d] for sgn,row in zip(signs,rows))
            cancelled = sum(-c for c in six if c<0)
            mu = tuple(sum(b>i for b in v) for i in range(v[0]))
            best = max(best or (0,), (cancelled,d,mu,six,net[d:d+4]))
    assert nonzero == (335 if off else 84)
    print("lambda' =",L,"nonzero =",nonzero,
          "largest cancellation at a leading +1: (cancelled,d,mu,signed six,next coeffs) =",
          best,"seconds",round(monotonic()-start,2),flush=True)
    raw.cache_clear()
    edges.cache_clear()
    hook.cache_clear()

for off in (0,1):
    resolve(off)
```
