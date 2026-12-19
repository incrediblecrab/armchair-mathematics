```python
from functools import cache
from collections import Counter
from math import factorial, comb
from time import monotonic

# All arithmetic is integral. B packs coefficients, not floating-point samples.
bits = 256
B = 1 << bits
digit = B - 1
JMAX = 32
mod = B**(JMAX + 1)
mask = mod - 1
start = monotonic()

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,) + z for i in range(min(n, cap), 0, -1)
                 for z in parts(n-i, i))

@cache
def ns(x):
    return sum(i*v for i, v in enumerate(x))

def dom(a, b):
    # All calls compare equal sizes.
    if len(a) > len(b):
        return False
    d = 0
    for i, v in enumerate(a):
        d += v - b[i]
        if d < 0:
            return False
    return True

def pack(xs):
    return sum(v << (bits*i) for i, v in enumerate(xs))

def digits(v, j):
    out = []
    for _ in range(j+1):
        a = v & digit
        if a >= B//2:
            a -= B
        out.append(a)
        v = (v-a) >> bits
    return out

@cache
def hstrips(a, r):
    # Add a horizontal r-strip; return new shape and increase in n(shape).
    if not a:
        return ((((r,) if r else ()), 0),)
    z = list(a) + [0]
    gaps = [(i, a[i-1]-z[i]) for i in range(1, len(z)) if a[i-1]>z[i]]
    out = []
    def visit(h, left, inc):
        if h == len(gaps):
            z[0] += left
            out.append((tuple(z if z[-1] else z[:-1]), inc))
            z[0] -= left
            return
        i, g = gaps[h]
        for x in range(min(g,left)+1):
            z[i] += x
            visit(h+1, left-x, inc+i*x)
            z[i] -= x
    visit(0, r, 0)
    return tuple(out)

@cache
def unitpow(e):
    return 1 - B**e if e <= JMAX else 1

@cache
def invunit(e):
    return sum(B**i for i in range(0, JMAX+1, e))

@cache
def column_co(a):
    # Reversed Kostka for standard content: q-hook formula with t^n(a) removed.
    v = 1
    for i in range(1, sum(a)+1):
        v = v*unitpow(i) & mask
    heights = Counter(c for r in a for c in range(1,r+1))
    for i,r in enumerate(a,1):
        for c in range(1,r+1):
            v = v*invunit(r-c+heights[c]-i+1) & mask
    return v

@cache
def co(a,b):
    # t^(n(b)-n(a)) K_ab(1/t), through degree 32.
    # Morris recursion (Bernstein adjoint applied to the first content part).
    if a == b:
        return 1
    if not dom(a,b):
        return 0
    if b[0] == 1:
        return column_co(a)
    out = 0
    for i,v in enumerate(a):
        r = v-i-b[0]
        if r < 0:
            break
        base = sum(a[:i])-i*v+i*(i+1)//2
        if base > JMAX:
            continue
        rem = tuple(y+1 for y in a[:i]) + a[i+1:]
        for beta, inc in hstrips(rem, r):
            shift = base+inc
            if shift <= JMAX and dom(beta,b[1:]):
                term = co(beta,b[1:]) << (bits*shift)
                out += -term if i%2 else term
    # True co-Kostka coefficients lie in [0,n!], strictly below B.
    return out & mask

def edge(lam, j):
    n = sum(lam)
    lower = [x for x in parts(n,lam[0]) if dom(lam,x)]
    near = [x for x in lower if ns(x)-ns(lam)<=j]
    W = {x:[0]*(j+1) for x in near}
    pref = pow(invunit(1), n, mod)
    for m in Counter(lam).values():
        for h in range(1,m+1):
            pref = pref*unitpow(h) & mask
    W[lam] = digits(pref,j)
    # Forward solve for t^(n(x)-n(lam)) (K^-1)_{lam,x} b_lam/(1-t)^n.
    for i,x in enumerate(near):
        xs = [(u,v) for u,v in enumerate(W[x]) if v]
        if not xs:
            continue
        for y in near[i+1:]:
            if not dom(x,y):
                continue
            h = ns(y)-ns(x)
            rev = co(x,y)
            wy = W[y]
            for d in range(min(h,j-h)+1):
                kd = (rev >> (bits*(h-d))) & digit
                if kd:
                    shift = h+d
                    for u,v in xs:
                        if u+shift>j:
                            break
                        wy[u+shift] -= v*kd
    # This proves that centered digit extraction is exact even after cancellation.
    assert factorial(n)*sum(sum(map(abs,w)) for w in W.values()) < B//2
    wp = [(x,pack(w)) for x,w in W.items() if any(w)]
    out = {}
    for mu in lower:
        v = sum(w*co(x,mu) for x,w in wp if dom(x,mu))
        out[mu] = digits(v,j)
    assert out[lam] == digits(pref,j)
    return out

# Independent finite-k census control: vertical Pieri on both sides at infinity.
# Work to order 3, enough for every j satisfying n(lam)+j<k at k=2,3,4.
cmask = [B**(p+1)-1 for p in range(4)]
cm = cmask[-1]

def unit(e):
    return 1-B**e if e<=3 else 1

def ui(e):
    return sum(B**i for i in range(0,4,e))

@cache
def gaussian(m,d):
    v = 1
    for i in range(1,d+1):
        v = v*unit(m-d+i)*ui(i) & cm
    return v

@cache
def removals(mu,r):
    groups = list(Counter(mu).items())
    out = []
    def visit(i,left,z,deg,weight):
        if i==len(groups):
            if not left:
                shift = ns(mu)-ns(z)-comb(r,2)-deg
                assert shift>=0
                if shift<=3:
                    out.append((z,shift,weight))
            return
        a,m = groups[i]
        for d in range(min(left,m)+1):
            tail = (a,)*(m-d) + ((a-1,)*d if a>1 else ())
            visit(i+1,left-d,z+tail,deg+d*(m-d),weight*gaussian(m,d)&cm)
    visit(0,r,(),0,1)
    return out

@cache
def source_neighbors(lam,k):
    r = lam.count(lam[0])
    rho = tuple(x for x in tuple(v-1 for v in lam[:r])+lam[r:] if x)
    ans = []
    for sig in parts(sum(lam),lam[0]):
        h = ns(sig)-ns(lam)
        if not 1<=h<=3 or not dom(lam,sig) or len(sig)<len(rho):
            continue
        pad = rho+(0,)*(len(sig)-len(rho))
        if any(v-u not in (0,1) for u,v in zip(pad,sig)):
            continue
        cols = {v for u,v in zip(pad,sig) if v!=u}
        val = 1
        for i,u in enumerate(rho):
            if sig[i]!=u:
                continue
            for c in cols:
                if c>u:
                    continue
                old = sum(z>=c for z in rho)-1-i
                new = sum(z>=c for z in sig)-1-i
                arm = u-c
                val = (val*unit(k*arm+new+1)*unit(k*(arm+1)+old)
                       *ui(k*(arm+1)+new)*ui(k*arm+old+1)) & cm
        ans.append((sig,h,val))
    return r,rho,ans

@cache
def finite(lam,mu,k,p):
    # t^(n(mu)-n(lam)) times the transition from P_lam(t^-k,t^-1)
    # to P_mu(t^-1). No Kostka data and no substitution q=0.
    if lam==mu:
        return 1
    if not dom(lam,mu):
        return 0
    r,rho,others = source_neighbors(lam,k)
    val = 0
    for nu,h,g in removals(mu,r):
        if h<=p and dom(rho,nu):
            val += (g*finite(rho,nu,k,p-h)) << (bits*h)
    for sig,h,g in others:
        if h<=p and dom(sig,mu):
            val -= (g*finite(sig,mu,k,p-h)) << (bits*h)
    return val & cmask[p]

@cache
def hookprod(lam,k):
    val = 1
    for i,v in enumerate(lam):
        for c in range(1,v+1):
            h = k*(v-c)+sum(z>=c for z in lam)-i
            val = val*unit(h)*ui(1) & cm
    return val

controls = triples = 0
for n in range(1,17):
    for lam in parts(n,n):
        if ns(lam)>3:
            continue
        ws = edge(lam,3-ns(lam))
        for k in (2,3,4):
            p = k-1-ns(lam)
            if p<0:
                continue
            for mu,row in ws.items():
                direct = digits(hookprod(lam,k)*finite(lam,mu,k,p),p)
                assert direct==row[:p+1], (lam,mu,k,direct,row)
                controls += p+1
                triples += 1
print("census: matched coefficients, triples, seconds",controls,triples,round(monotonic()-start,2),flush=True)

for s in (4,8,16):
    count = pairs = nneg = nzero = drops = 0
    lo = [None]*33
    hi = [None]*33
    largest = None
    jobs = sorted((a+b+c+s,(a,b,c)+(1,)*s)
                  for a in range(4,8) for b in range(2,5) for c in range(2,b+1))
    for n,lam in jobs:
        rows = edge(lam,32)
        count += 1
        pairs += len(rows)
        for mu,row in rows.items():
            assert row[0]==1
            drops += sum(v<u for u,v in zip(row,row[1:]))
            for j,v in enumerate(row):
                lo[j] = v if lo[j] is None else min(lo[j],v)
                hi[j] = v if hi[j] is None else max(hi[j],v)
                nzero += v==0
                if v<0:
                    nneg += 1
                    if nneg<=3:
                        k = ns(lam)+j+1
                        D = k*sum(comb(r,2) for r in lam)+ns(mu)
                        print("NEGATIVE",lam,mu,k,D-j,v,flush=True)
            if largest is None or row[-1]>largest[0]:
                largest = row[-1],lam,mu,row[:4]
    print("tail",s,"sources/pairs/entries",count,pairs,33*pairs,
          "negative/zero/adjacent-decreases",nneg,nzero,drops,
          "min(j=0,1,2,16,32)",[lo[j] for j in (0,1,2,16,32)],
          "max(j=0,1,2,16,32)",[hi[j] for j in (0,1,2,16,32)],
          "max32 witness",largest,"seconds",round(monotonic()-start,2),flush=True)
    co.cache_clear()
```
