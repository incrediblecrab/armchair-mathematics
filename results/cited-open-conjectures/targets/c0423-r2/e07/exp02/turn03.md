```python
from fractions import Fraction
from math import isqrt, prod
from time import monotonic
from sympy import factorint, isprime, primerange, sqrt_mod

forced = {11, 17, 23, 29, 41, 47, 191}
free = [q for q in primerange(11, 128) if q not in forced]
chis, traces, signs = {}, {}, {}
for q in sorted(forced | set(free)):
    L = [-1]*q
    L[0] = 0
    for x in range(1, (q+1)//2):
        L[x*x % q] = 1
    chis[q] = L
    a = traces[q] = -sum(L[(4*x**3+5*x*x-10*x+5) % q] for x in range(q))
    factors = {s: Fraction((q-s)**2, q*(q-a*s+s*s)) for s in (-1, 0, 1)}
    signs[q] = -1 if q in forced else max(factors, key=factors.get)

m = prod(q for q in free if signs[q] == 0)
assert m == 31*61
r = 11*pow(21*m, -1, 40) % 40
base = r + 40*((191-r)//40+1)
cutoffs = (101, 103, 107, 109, 113, 127)
core = sorted(forced | {q for q in free if q <= 101 and signs[q]})

# One bit per p=base+40*k, in increasing order.  Pack several
# coprime periods together so each window needs fewer big-integer ANDs.
B = 1 << 20
window = (1 << B)-1
groups = []
for q in core:
    if not groups or prod(groups[-1])*q > 100_000:
        groups.append([])
    groups[-1].append(q)

def mask_for(group):
    period = prod(group)
    bits = bytearray((period+7)//8)
    allowed = {q: [chis[q][(-42*m*(base+40*k)) % q] == signs[q]
                   for k in range(q)] for q in group}
    for i in range(period):
        if all(allowed[q][i % q] for q in group):
            bits[i >> 3] |= 1 << (i & 7)
    mask = int.from_bytes(bits, "little")
    length = period
    while length < B+period:
        mask |= mask << length
        length *= 2
    return period, mask & ((1 << (B+period))-1)

masks = [mask_for(g) for g in groups]

def gmul(A, B):
    a,b = A
    c,d = B
    return a*c-b*d, a*d+b*c

def witness(t):
    for w in range(min(128, isqrt(t)//5)+1):
        d = t-25*w*w
        fac = factorint(d)
        if any(q%4 == 3 and e%2 for q,e in fac.items()):
            continue
        uv = (1,0)
        for q,e in fac.items():
            q,e = int(q),int(e)
            if q%4 == 3:
                uv = gmul(uv, (q**(e//2),0))
                continue
            if q == 2:
                g = (1,1)
            else:
                root = int(sqrt_mod(-1,q))
                a,b = q,min(root,q-root)
                while b*b > q:
                    a,b = b,a%b
                c = isqrt(q-b*b)
                assert b*b+c*c == q
                g = (b,c)
            for _ in range(e):
                uv = gmul(uv,g)
        u,v = uv
        assert u*u+v*v == d
        if not u%2:
            u,v = v,u
        if u%5 != 1:
            u = -u
        if v%5 != 1:
            v = -v
        x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
        assert t == 20*(x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2)+2
        return w,(x,y,z)

found = {}
limit = 500_000_000_000
start = monotonic()
for k0 in range(0,(limit-base)//40+1,B):
    bits = window
    for period,mask in masks:
        bits &= mask >> (k0 % period)
    while bits:
        lo = bits & -bits
        bits ^= lo
        p = base+40*(k0+lo.bit_length()-1)
        if p > limit or not isprime(p):
            continue
        t = 42*m*p
        assert t%80 == 22 and all(chis[q][-t%q] == signs[q] for q in core)
        for Y in cutoffs:
            if chis[Y][-t%Y] != signs[Y]:
                break
            if Y not in found:
                found[Y] = p
                assert all(chis[q][-t%q] == signs[q] for q in free if q <= Y)
                print("Y, least p, t, n, (least w,P witness):",
                      Y,p,t,(t-2)//20,witness(t),flush=True)
        if len(found) == len(cutoffs):
            break
    if len(found) == len(cutoffs) or monotonic()-start > 200:
        break
assert found.get(101) == 594975581
print("unresolved cutoffs:", sorted(set(cutoffs)-found.keys()))
if len(found) < len(cutoffs):
    print("exhausted p <=", min(limit,base+40*(k0+B)-1))
```
