```python
from fractions import Fraction as F
from math import isqrt
from sympy import isprime, primerange, sqrt_mod, factorint

# Match optimized and all-minus progressions at the same CRT index k.
# Compare signed scores for misses, and p*S^4 for the Euler-product hypothesis:
# the latter is proportional to (L_E/L_D^2)^2 within this fixed local class.
def chi(v, q):
    a = pow(v % q, (q-1)//2, q)
    return -1 if a == q-1 else a

def crt_step(r, M, u, q):
    return r + M * (((u-r)*pow(M, -1, q)) % q)

groups = {}
ro = rc = 431
M = 840
gain = F(1)
for q in primerange(11, 20):
    points = 1 + sum((y*y + x*y + y - x**3 - x*x + 3*x - 1) % q == 0
                     for x in range(q) for y in range(q))
    a = q+1-points
    s = 1 if a >= 3 else -1
    local = lambda e: F((q-e)**2, q*(q+1-a*e))
    gain *= local(s)/local(-1)
    u = lambda e: next(i for i in range(1, q) if chi(-8*i, q) == e)
    ro, rc = crt_step(ro, M, u(s), q), crt_step(rc, M, u(-1), q)
    M *= q
    N = {13: 96, 17: 32, 19: 12}.get(q, 0)
    if N:
        pairs = []
        k = max(0, (10_000_001 - min(ro, rc))//M + 1)
        while len(pairs) < N:
            po, pc = ro+k*M, rc+k*M
            if isprime(po) and isprime(pc):
                pairs.append((k, po, pc))
            k += 1
        groups[q] = pairs
        print("B,ro,rc,M,gain,count,k_range,p_range:", q,ro,rc,M,gain,N,
              (pairs[0][0],pairs[-1][0]),(min(pairs[0][1:]),max(pairs[-1][1:])),flush=True)

pmax = max(max(row[1:]) for pairs in groups.values() for row in pairs)
assert pmax < 2**64
Amax = isqrt(8*pmax//3)
primes = list(primerange(2, Amax+1))
spf = list(range(Amax+1))
for q in primes:
    if q*q > Amax:
        break
    for j in range(q*q, Amax+1, q):
        if spf[j] == j:
            spf[j] = q
pp, inv = [1]*(Amax+1), [0]*(Amax+1)
for a in range(2, Amax+1):
    q = spf[a]
    m = a//q
    pp[a] = q*pp[m] if m % q == 0 else q
    if pp[a] != a:
        inv[a] = pow(a//pp[a], -1, pp[a])

small = {q:{x*x % q:x for x in range(q)} for q in primes if q <= 251}
iroot = {q:pow(2,(q-1)//4,q) for q in primes if q%8 == 5}
inv5 = {q:pow(5,-1,q) for q in primes if q != 5}

def root(v,q):
    v %= q
    if q in small:
        return small[q].get(v)
    if q%4 == 3:
        x = pow(v,(q+1)//4,q)
    elif q%8 == 5:
        x = pow(v,(q+3)//8,q)
        if x*x%q != v:
            x = x*iroot[q]%q
    else:
        return sqrt_mod(v,q)
    return x if x*x%q == v else None

def class_number(t):
    A = isqrt(4*t//3)
    roots = [()]*(A+1)
    roots[1] = (0,)
    h = 1
    for a in range(2,A+1):
        Q = pp[a]
        d = a//Q
        if d > 1:
            if roots[d] and roots[Q]:
                I = inv[a]
                roots[a] = tuple(x + d*(((y-x)*I)%Q)
                                 for x in roots[d] for y in roots[Q])
        elif a == 2:
            roots[a] = (0,)
        elif a%2:
            q = spf[a]
            if q == a:
                x = root(-t,q)
                if x is not None:
                    roots[a] = (x,q-x)
            elif roots[a//q]:
                m = a//q
                x = roots[m][0]
                x += m*((((-t-x*x)//m)*pow(2*x,-1,q))%q)
                roots[a] = (x,a-x)
        if a*a < t:
            h += len(roots[a])
        else:
            for x in roots[a]:
                k = x if 2*x <= a else x-a
                z = t + k*k - a*a
                h += z > 0 or (z == 0 and k >= 0)
    return h

def slices(t):
    W = isqrt(t)//5
    rem = [t-25*w*w for w in range(W+1)]
    for w in range(0,W+1,2):
        rem[w] //= 2  # exactly one factor of 2
    cnt = [4]*(W+1)
    for q in primes:
        if q*q > t:
            break
        if q in (2,5):
            continue
        x = root(t,q)
        if x is None:
            continue
        x = x*inv5[q]%q
        assert x  # q <= sqrt(2p) < p
        for start in (x,q-x):
            for w in range(start,W+1,q):
                if not cnt[w]:
                    continue
                m = rem[w]//q
                e = 1
                while m%q == 0:
                    m //= q
                    e += 1
                rem[w] = m
                if q%4 == 1:
                    cnt[w] *= e+1
                elif e%2:
                    cnt[w] = 0
    for w,m in enumerate(rem):
        if cnt[w] and m > 1:
            cnt[w] = 2*cnt[w] if m%4 == 1 else 0
    return cnt

cache = {}
def measure(p):
    if p not in cache:
        h = class_number(2*p)
        c = slices(2*p)
        rf = 2*sum(c)-c[0]
        assert rf%16 == 0
        S = 1-F(5*rf,12*h)
        cache[p] = S, p, h, rf, F(5*rf-12*h,16), next((w for w,v in enumerate(c) if v),None)
    return cache[p]

def witness(row):
    S,p,h,rf,b,w = row
    if rf == 0:
        obs = []
        for j in range(isqrt(2*p)//5+1):
            obs.append(next(q for q,e in factorint(2*p-25*j*j).items() if q%4==3 and e%2))
        return "miss: (p, least obstructing primes by w)",p,obs
    m = 2*p-25*w*w
    for u in range(isqrt(m//2)+1):
        v = isqrt(m-u*u)
        if v*v != m-u*u:
            continue
        if u%2 == 0:
            u,v = v,u
        u = u if u%5 == 1 else -u
        v = v if v%5 == 1 else -v
        x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
        n = (p-1)//10
        assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
        return n,x,y,z
    raise AssertionError("positive slice without witness")

assert measure(11)[:5] == (1,11,2,0,F(-3,2))
assert measure(11_448_791)[:5] == (F(19,201),11_448_791,1340,2912,-95)

def comparison(x,y):
    return (x>y)-(x<y)

seen_opt, seen_ctl = set(), set()
for B,pairs in groups.items():
    opt = [measure(po) for k,po,pc in pairs]
    ctl = [measure(pc) for k,po,pc in pairs]
    seen_opt.update(r[1] for r in opt)
    seen_ctl.update(r[1] for r in ctl)
    for label,metric in (("signed",lambda r:r[0]),("p*S^4",lambda r:r[1]*r[0]**4)):
        diffs = [comparison(metric(o),metric(c)) for o,c in zip(opt,ctl)]
        print("B",B,label,"optimized wins/ties/losses",
              tuple(diffs.count(v) for v in (1,0,-1)),flush=True)
    for label,rows in (("optimized",opt),("all-minus",ctl)):
        ordered = sorted(rows)
        print("B",B,label,"positive scores",sum(v[0]>0 for v in rows),
              "min/max score",str(ordered[0][0]),str(ordered[-1][0]),
              "min rf",min(r[3] for r in rows),
              "best (S,p,h,rf,b,first_w)",*[str(v) for v in ordered[-1]],
              "P witness (n,x,y,z)",witness(ordered[-1]),flush=True)
print("distinct optimized/control/union",len(seen_opt),len(seen_ctl),len(seen_opt|seen_ctl),
      "misses",[p for p in sorted(seen_opt|seen_ctl) if measure(p)[3] == 0],flush=True)
```
