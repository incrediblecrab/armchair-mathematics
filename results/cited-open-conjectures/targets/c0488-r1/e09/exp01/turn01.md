```python
from functools import cache
from itertools import combinations, product
from math import comb
from collections import Counter

g = (1, 5, 9, 10, 11, 6, 2)
point = (1, 5, 14, 24, 29, 24, 16, 5)
omega = sorted((a for a in product(range(4), repeat=6)
                if sum(a) == 3 and 3 not in a[1:5]), reverse=True)
print("omega'_8, H'_8:", omega[7], sum(x*3**(4-i) for i,x in enumerate(omega[7][:5])))

def trim(h):
    h = tuple(h)
    return h[:next((i+1 for i in reversed(range(len(h))) if h[i]), 0)]

def at(h, i):
    return h[i] if 0 <= i < len(h) else 0

def le(h, k):
    return all(x <= at(k,i) for i,x in enumerate(h))

@cache
def ci(v,q):
    a = [1]
    for j in range(v):
        n = 2 if j < q else 3
        a = [sum(at(a,i-k) for k in range(n)) for i in range(len(a)+n-1)]
    return tuple(a)

def link(h,u):
    return trim(x-at(h,len(u)-1-i) for i,x in enumerate(u))

print("mixed CI, point length, residual:", ci(5,1), sum(point), link(point,ci(5,1)))
assert link(point,ci(5,1)) == g
print("four quadrics + cubic, degree 6:", at(ci(5,4),6))
print("s, product dimension, upper ambient dimension, guaranteed intersection dimension:")
for s in (1,2,3):
    ambient = 14-(2*s+1)
    print(s, 7-s, ambient, (7-s)+5-ambient)
shadow = Counter(len({i+j for i in A for j in range(5)})
                 for A in combinations(range(13),3))
print("binary degree-12 pivot triples: degree-16 shadow histogram", sorted(shadow.items()))
print("quartic-curve case: maximum g4 =", 17-min(shadow))

@cache
def growth(n,i):
    a = 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        a += comb(k+1,j+1)
    return a

def mac(h):
    if not h:
        return True
    return h[0] == 1 and all(
        h[i+1] <= growth(h[i],i) - int(i>=2 and h[i]>0)
        for i in range(1,len(h)-1)
    ) and (len(h)<3 or h[1]>0)

# The audited lower bounds in the prompt, used only in the last pass.
min_length = (0,18,24,26,27,36,42,44,45,48,50,51,52,53,54,60,
              62,63,66,68,69,70,71,72,74,75,76,77,78,79,80,81)

# Generate h=b+z*c, with both pieces nonzero, BPF cubics and the
# indicated inherited mixed-CI bounds. c is also a quotient of h.
def raw_splits(h,vb,qb,vc,qc):
    ub,uc = ci(vb,qb),ci(vc,qc)
    n = len(h)
    def rec(i,b,c):
        if i == n:
            yield trim(b),trim(c)
            return
        lo = max(0,h[i]-at(ub,i))
        hi = min(h[i],at(h,i-1),at(uc,i-1))
        if i == 1:
            lo,hi = max(lo,1),min(hi,1)
        if i >= 2:
            mb = growth(b[-1],i-1)-int(i>=3 and b[-1]>0)
            lo = max(lo,h[i]-mb)
        if i >= 3:
            mc = growth(c[-1],i-2)-int(i>=4 and c[-1]>0)
            hi = min(hi,mc)
        for y in range(lo,hi+1):
            yield from rec(i+1,b+(h[i]-y,),c+(y,))
    if n >= 2:
        yield from rec(1,(1,),())

@cache
def valid(v,q,h,stage):
    if not h:
        return True
    u = ci(v,q)
    if not le(h,u):
        return False
    return all(local(v,q,x,stage) for x in (h,link(h,u)))

@cache
def local(v,q,h,stage):
    if not h:
        return True
    if not mac(h):
        return False
    if stage >= 2:
        t = sum(h[5:])
        if t >= len(min_length) or sum(h) < min_length[t]:
            return False
    e = at(h,1)
    if e < v:
        return valid(e,max(0,q-v+e),h,stage)
    if v == 0:
        return h == (1,)
    k = comb(v+1,2)-at(h,2)
    if k and q == 0 and not valid(v,1,h,stage):
        return False
    if stage == 0:
        return True
    if k >= 2 and q < 2 and not valid(v,2,h,stage):
        # Without a coprime pair all k independent quadrics share
        # a linear factor. Its colon kills k independent linears.
        if k > v or not any(
            valid(v-1,max(0,q-1),b,stage) and
            valid(v-k,max(0,q-k),c,stage)
            for b,c in raw_splits(h,v-1,max(0,q-1),v-k,max(0,q-k))
        ):
            return False
    if at(h,2) <= 2*v-2:
        r = max(0,q-1)
        opts = [(b,c) for b,c in raw_splits(h,v-1,r,v-1,r)
                if valid(v-1,r,b,stage) and valid(v-1,r,c,stage)]
        return any(le(c,e2) and le(p,b)
                   for b,c in opts for e2,p in opts)
    return True

raw = list(raw_splits(g,4,0,4,0))
print("outer oriented splits after elementary CI/growth caps:", len(raw))
for stage in range(3):
    opts = [(b,c) for b,c in raw if valid(4,0,b,stage) and valid(4,0,c,stage)]
    pairs = [(i,j) for i,(b,c) in enumerate(opts) for j,(e,p) in enumerate(opts)
             if le(c,e) and le(p,b)]
    sq = [i for i,(b,c) in enumerate(opts) if le(c,b)]
    print("stage, oriented, compatible ordered pairs, square-compatible:",
          stage,len(opts),len(pairs),len(sq))
    if stage == 2:
        print("participating oriented splits:", [opts[i] for i in sorted({i for i,j in pairs})][:30])
```
