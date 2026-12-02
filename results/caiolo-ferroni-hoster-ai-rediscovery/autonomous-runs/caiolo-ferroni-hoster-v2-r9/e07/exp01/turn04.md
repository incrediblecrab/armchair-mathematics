```python
from functools import cache
from itertools import product
from math import comb, gcd
from collections import Counter
from time import monotonic

@cache
def ga(n,k,v):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return ga(n-1,k-1,v)+v**k*ga(n-1,k,v)

@cache
def pts(f,s):
    return (s**f-1)//(s-1)

@cache
def span(h,k,s):
    if k<h or k>pts(h,s):
        return 0
    return comb(pts(h,s),k)-sum(ga(h,j,s)*span(j,k,s) for j in range(h))

@cache
def eligible(f,k,lo,s):
    if lo<=0:
        return comb(pts(f,s),k)
    return sum(ga(f,h,s)*span(h,k,s) for h in range(lo,min(k,f)+1))

def rows(r):
    return [[0]*(l//2+1) for l in range(r)]

def add(p,v,n):
    for j,c in enumerate(v):
        p[j] += n*c

def solve(S):
    gs = [()]
    for l,row in enumerate(S):
        p = row.copy()
        for j,c in enumerate(gs[l]):
            p[j] -= c
        if l:
            for j,c in enumerate(gs[l-1]):
                p[j+1] -= c
        gs.append(tuple(p))
    r = len(S)
    jtop = list(gs[r])+[0]*(r//2+1-len(gs[r]))
    for j,c in enumerate(gs[r-1]):
        jtop[j+1] += c
    return tuple(gs),tuple(jtop)

@cache
def mixed(i,k,q):
    if i+k == 0:
        return (1,)
    S = rows(i+k)
    for u in range(i+1):
        for v in range(k+1):
            if (u,v)!=(i,k):
                add(S[u+v],mixed(u,v,q),ga(i,u,q)*comb(k,v))
    return solve(S)[1]

@cache
def free(a,q,f,s):
    S = rows(a+f)
    for j in range(f):
        add(S[a+j],free(a,q,j,s)[1],ga(f,j,s))
    for i in range(a):
        ax = ga(a,i,q)
        for k in range(min(pts(f,s),a+f-i-1)+1):
            n = eligible(f,k,i+k-a+1,s)
            if n:
                add(S[i+k],mixed(i,k,q),ax*n)
    return solve(S)

# Certify a regular Sturm chain with positive leading and constant
# coefficients in every degree. These signs give V(-infinity)=d, V(0)=0.
# Use integer balls; norms are rescaled only by positive powers of 2.
def norm(p,bits):
    sh = max(max(abs(c),e).bit_length() for c,e in p)-bits
    if sh<=0:
        return p
    mask = (1<<sh)-1
    return [(c>>sh,(e+(c&mask)+mask)>>sh) for c,e in p]

def mul(x,y):
    a,e = x
    b,f = y
    return a*b,abs(a)*f+abs(b)*e+e*f

def attempt(p,q,bits):
    p = norm([(v,0) for v in p],bits)
    q = norm([(v,0) for v in q],bits)
    while True:
        endpoints = (q[0],q[-1])
        if any(c+e<=0 for c,e in endpoints):
            return False
        if any(c-e<=0 for c,e in endpoints):
            return None
        if len(q)==1:
            return True
        a,b = p[-1],q[-1]
        ab,bb = mul(a,b),mul(b,b)
        h,e = mul(b,p[-2])
        k,f = mul(a,q[-2])
        u = h-k,e+f
        # The next polynomial is -lc(q)^2 * rem(p,q).
        out = []
        for j in range(len(q)-1):
            h,e = mul(u,q[j])
            k,f = mul(bb,p[j])
            v,w = mul(ab,q[j-1]) if j else (0,0)
            out.append((h+v-k,e+w+f))
        p,q = q,norm(out,bits)

def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    h = gcd(*p)
    return [v//h for v in p]

def negrem(p,q):
    r = list(p)
    while len(r)>=len(q):
        shift = len(r)-len(q)
        h = gcd(r[-1],q[-1])
        a = abs(q[-1])//h
        b = r[-1]//h*(1 if q[-1]>0 else -1)
        r = [a*v for v in r]
        for j,v in enumerate(q):
            r[j+shift] -= b*v
        r = prim(r)
    return [-v for v in r]

def regular(p,q):
    for bits in (128,384,1024,3072,8192):
        test = attempt(p,q,bits)
        if test is not None:
            return test
    p,q = prim(list(p)),prim(list(q))
    while q and len(q)==len(p)-1 and q[0]>0 and q[-1]>0:
        if len(q)==1:
            return True
        p,q = q,negrem(p,q)
    return False

def squarefree_sturm(g):
    import sympy as sp
    x = sp.Symbol("x")
    p = sp.Poly.from_list(list(reversed(g)),x,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def V(vals):
        signs = [v>0 for v in vals if v]
        return sum(1 for a,b in zip(signs,signs[1:]) if a!=b)
    return p.degree(),V([s.LC()*(-1)**s.degree() for s in seq]),V([s.eval(0) for s in seq])

# For c=h/256>1, let Q=h^d*P(t)-256^d*P(c*t).
# A positive regular chain for (P,Q) is equivalent to strict interlacing
# of P and P(c*t), i.e. every consecutive negative-root magnitude ratio > c.
def mesh(g,h):
    if h==256:
        return True
    d = len(g)-1
    q = [v*(h**d-h**j*256**(d-j)) for j,v in enumerate(g[:-1])]
    return regular(g,q)

assert regular((2,3,1),(3,2))
assert not regular((1,1,1),(1,2))
assert not regular((4,4,1),(4,2))
assert mesh((2,3,1),511) and not mesh((2,3,1),512)
assert free(3,2,2,4)[0][5] == (145,1797,879)
assert free(2,4,3,2)[0][5] == (147,1901,945)

stages = [
    [(4,16),(16,4),(8,12),(12,8),(12,12)],
    [(4,24),(24,4),(8,20),(20,8),(12,16),(16,12),(16,16)],
    [(8,24),(24,8),(12,20),(20,12),(16,20),(20,16),(20,20)],
    [(12,24),(24,12),(16,24),(24,16),(20,24),(24,20),(24,24)],
]
fields = [(2,2),(2,8),(8,2),(4,16),(16,4),(2,256),(256,2),(64,256),(256,64)]
start = monotonic()
tally,simple = Counter(),Counter()
bounds = {}
done = []
stop = False
for si,dims in enumerate(stages,1):
    for a,b in dims:
        nf = 0
        for q,s in fields:
            if monotonic()-start > 235:
                stop = True
                break
            gs = free(a,q,b,s)[0]
            for r in range(5,a+b+1):
                g = gs[r]
                d = (r-1)//2
                assert len(g)==d+1 and min(g)>0
                key = (a,q,b,s,r)
                tally[r] += 1
                if not regular(g,[j*g[j] for j in range(1,len(g))]):
                    sf,vm,vz = squarefree_sturm(g)
                    if vm-vz != sf:
                        print("CANDIDATE",key,"ascending gamma",g,"squarefree Sturm",sf,vm,vz,flush=True)
                        raise SystemExit
                    assert sf<d
                    print("Repeated negative gamma root:",key,"squarefree degree",sf,flush=True)
                    continue
                simple[r] += 1
                band = (r-1)//8
                if band not in bounds:
                    hi = 512
                    while mesh(g,hi):
                        hi = 2*hi-256
                else:
                    hi = bounds[band][0]+1
                    if mesh(g,hi):
                        continue
                lo = 256
                while hi-lo>1:
                    mid = (hi+lo)//2
                    if mesh(g,mid):
                        lo = mid
                    else:
                        hi = mid
                bounds[band] = (lo,key)
            nf += 1
        if nf:
            done.append((a,b,nf))
        if stop:
            break
    print("stage",si,"covered",done,"cumulative tests",sum(tally.values()),
          "elapsed seconds",int(monotonic()-start),flush=True)
    if stop:
        break
print("Fields in prefix order:",fields)
print("r, tested, simple squarefree Sturm degree=floor((r-1)/2):")
for r in sorted(tally):
    print(r,tally[r],simple[r])
print("Minimum consecutive gamma-root magnitude ratio in each band is in (lo/256,(lo+1)/256].")
for band,(lo,key) in sorted(bounds.items()):
    print((max(5,8*band+1),min(max(tally),8*band+8)),lo,key)
```
