```python
from functools import cache
from itertools import accumulate
from math import factorial, prod, comb
from collections import defaultdict
from pathlib import Path
import tempfile, gzip, json, time

out = Path(tempfile.mkdtemp(prefix="macdonald-prefix-", dir="."))
print("DATA", str(out), flush=True)
N = 11

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((i,) + p for i in range(1, cap + 1) for p in parts(n-i, i))

@cache
def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

def dom(a, b):
    return all(x >= y for x, y in zip(accumulate(a+(0,)*len(b)), accumulate(b)))

def core(a, b):
    return len(a) < len(b) and all(x > y for x, y in
        zip(accumulate(a+(0,)*len(b)), list(accumulate(b))[:-1]))

def add(p, q):
    r = list(p) + [0]*max(0, len(q)-len(p))
    for j, v in enumerate(q):
        r[j] += v
    return tuple(r)

def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i+j] += u*v
    return tuple(r)

@cache
def gauss(n,r):
    assert 0 <= r <= n
    if r in (0,n):
        return (1,)
    return add(gauss(n-1,r), (0,)*(n-r)+gauss(n-1,r-1))

@cache
def vertical(p, r):
    ans = []
    for h in parts(sum(p)+r):
        m = max(len(p),len(h))
        if not all(x-y in (0,1) for x,y in
                   zip(h+(0,)*(m-len(h)), p+(0,)*(m-len(p)))):
            continue
        v = (1,)
        hp, pp = conj(h), conj(p)
        for i,u in enumerate(hp):
            v = mul(v,gauss(u-(hp+(0,))[i+1],u-(pp[i] if i<len(pp) else 0)))
        ans.append((h,v))
    return ans

@cache
def elementary(cols):
    if not cols:
        return {():(1,)}
    ans = {}
    for p,w in elementary(cols[:-1]).items():
        for h,v in vertical(p,cols[-1]):
            ans[h] = add(ans.get(h,()),mul(w,v))
    return ans

@cache
def masks(s, r):
    if not r:
        return (0,)
    if r == s.bit_count():
        return (s,)
    b = s & -s
    return masks(s-b,r) + tuple(b+t for t in masks(s-b,r-1))

def evaluate(p, base):
    a = 0
    for v in reversed(p):
        a = a*base+v
    return a

def digits(x, w):
    base = 1 << w
    half = base >> 1
    while x:
        v = ((x+half) & (base-1))-half
        yield v
        x = (x-v) >> w

def hhl_row(lam, targets, width):
    # A_nu = q^{n(lam')} [m_{nu'}] Htilde_lam(q^{-1},t).
    # Read a French diagram from top to bottom, left to right.
    n = sum(lam)
    cells = [(i,j) for i in reversed(range(len(lam))) for j in range(lam[i])]
    att = [sum(1 << v for v,(i2,j2) in enumerate(cells)
               if (i2==i and j2>j) or (i2==i-1 and j>j2)) for i,j in cells]
    up = [(1 << cells.index((i+1,j))) if (i+1,j) in cells else 0 for i,j in cells]
    arm = [lam[i]-j-1 for i,j in cells]
    leg1 = [sum(z>j for z in lam[i:]) for i,j in cells]
    size = 1 << n
    U, A, L, interior = ([0]*size for _ in range(4))
    for s in range(1,size):
        bit = s & -s
        i = bit.bit_length()-1
        z = s-bit
        U[s] = U[z] | up[i]
        A[s], L[s] = A[z]+arm[i], L[z]+leg1[i]
        interior[s] = interior[z]+(att[i]&z).bit_count()
    off = sum(comb(a,2) for a in lam[1:])
    aq = sum(comb(a,2) for a in lam)
    stride = 1+sum(i*a for i,a in enumerate(lam))
    w = factorial(n).bit_length()+1
    mask = (1<<w)-1

    @cache
    def fill(s, alpha):
        if len(alpha)==1:
            return 1 << (w*stride*interior[s])
        total = 0
        for t in masks(s,alpha[0]):
            rest = s^t
            desc = U[t]&rest
            # Non-inversions with earlier cell in the current minimum group.
            cnt = 0
            bits = t
            while bits:
                bit = bits & -bits
                cnt += (att[bit.bit_length()-1]&s).bit_count()
                bits -= bit
            exponent = (cnt+A[desc])*stride+L[desc]
            total += fill(rest,alpha[1:]) << (w*exponent)
        return total

    answer = {}
    for nu in targets:
        alpha = conj(nu)
        raw = fill(size-1,alpha)
        shift = w*off*stride
        assert raw == (raw >> shift) << shift
        raw >>= shift
        row, check = [], 0
        for a in range(aq+1):
            tpoly = []
            for b in range(stride):
                v = raw & mask
                raw >>= w
                tpoly.append(v)
                check += v
            row.append(evaluate(tpoly,1<<width))
        assert not raw and check == factorial(n)//prod(factorial(i) for i in alpha)
        answer[nu] = row
    fill.cache_clear()
    return answer

def binom_factor(F, a, b):
    G = dict(F)
    for (i,j),v in F.items():
        key = (i+a,j+b)
        G[key] = G.get(key,0)-v
    return {key:v for key,v in G.items() if v}

def main(n):
    ps = sorted(parts(n))
    E = {v:elementary(conj(v)) for v in ps}
    bound = {}
    for v in ps:
        assert E[v][v] == (1,)
        bound[v] = factorial(n)//prod(factorial(i) for i in conj(v))
        for u,w in E[v].items():
            if u!=v:
                assert dom(v,u)
                bound[v] += sum(w)*bound[u]
    width = max(v.bit_length() for v in bound.values())+n+2
    B = 1 << width
    packed = {v:[(u,evaluate(p,B)) for u,p in E[v].items() if u!=v] for v in ps}
    bmu = {v:prod(1-B**j for i in set(v) for j in range(1,v.count(i)+1)) for v in ps}
    data = []
    for l in ps:
        targets = [v for v in ps if dom(l,v)]
        M = hhl_row(l,targets,width)
        C = {}
        for v in targets:
            row = M[v]
            for u,e in packed[v]:
                for a,c in enumerate(C[u]):
                    row[a] -= e*c
            C[v] = row
            if core(l,v):
                data.append([l,v,[(a,b,c) for a,x in enumerate(row)
                                  for b,c in enumerate(digits(x,width)) if c]])
            if l==v or len(v)==n or (l==(5,3,2) and v==(4,4,1,1)):
                F = {(a,b):c for a,x in enumerate(row)
                     for b,c in enumerate(digits(x*bmu[v],width)) if c}
                if l==v:
                    ref = {(0,0):1}
                    for i,z in enumerate(l):
                        for j in range(z):
                            ref = binom_factor(ref,z-1-j,sum(y>j for y in l[i:]))
                elif len(v)==n:
                    ref = {(sum(comb(z,2) for z in l),0):1}
                    for j in range(1,n+1):
                        ref = binom_factor(ref,0,j)
                else:
                    ref = {(2,0):1}
                    for a,b in [(0,1),(0,2)]*2+[(4,3),(3,3),(2,2),(2,2),(1,2),(0,1)]:
                        ref = binom_factor(ref,a,b)
                assert F==ref,(l,v)
    with gzip.open(out/f"core-{n}.json.gz","wt") as f:
        json.dump(data,f,separators=(",",":"))
    return len(data),sum(len(l)>1 and v[0]>1 for l,v,_ in data)

start = time.monotonic()
for n in range(2,N+1):
    print("degree, cores, nonrow/noncolumn cores, seconds:",n,*main(n),
          round(time.monotonic()-start,2),flush=True)
```
