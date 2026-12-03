```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial
from time import monotonic

nmax = 15
start = monotonic()

@cache
def parts(n, cap=15):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

@cache
def col(p, j):
    return sum(a >= j for a in p)

@cache
def horizontal(p, v):
    if len(v) > len(p):
        return False
    return all(a >= b >= c for a, b, c in
               zip(p, v + (0,)*(len(p)-len(v)), p[1:] + (0,)))

@cache
def pred(p, r):
    # Q_p[X+w] uses phi_{p/v}, not the branching coefficient of P_p.
    out = []
    for v in parts(sum(p)-r):
        if not horizontal(p, v):
            continue
        changed = {j for j in range(1, p[0]+1) if col(p,j) > col(v,j)}
        phi = tuple(col(p,j)-col(p,j+1) for j in changed if j+1 not in changed)
        out.append((v, phi))
    return out

@cache
def cp(p):
    return Counter((a-j+1, col(p,j)-i-1)
                   for i,a in enumerate(p) for j in range(1,a+1))

@cache
def psi(p, v):
    # Product b_v(s)/b_p(s) in the changed rows outside the changed columns.
    e = Counter()
    for i,b in enumerate(v):
        if p[i] == b:
            continue
        for j in range(1,b+1):
            if col(v,j) != col(p,j):
                continue
            l = col(v,j)-i-1
            e[b-j, l+1] += 1
            e[b-j+1, l] -= 1
            e[p[i]-j, l+1] -= 1
            e[p[i]-j+1, l] += 1
    return e

@cache
def dominates(p, u):
    return all(a >= b for a,b in zip(accumulate(p+(0,)*len(u)), accumulate(u)))

# This is a bound on the l1 norm of A, not on its normalized quotient.
# For each monomial coefficient of J use the signed super-filling formula:
# at most 2^n n! terms. For Q'_mu use its Schur expansion, sum K(1)
# <= sum f^tau <= n!, and at most n! Jacobi-Trudi terms per Schur function.
bound = 2**15 * factorial(15)**3
bits = 8*((bound.bit_length()+8)//8)
base = 1 << bits
half = base >> 1

@cache
def bias(count):
    return half*((1 << (bits*count))-1)//(base-1)

def unpack(z):
    count = (abs(z).bit_length()+bits-1)//bits + 1
    s = (z+bias(count)).to_bytes(count*(bits//8), "little")
    a = [int.from_bytes(s[i:i+bits//8],"little")-half
         for i in range(0,len(s),bits//8)]
    while a and not a[-1]:
        a.pop()
    return a

def mul(z, shifts):
    for s in shifts:
        z -= z << s
    return z

def divfactor(z, s):
    if not z:
        return 0
    # Invert 1-2^s modulo a power of two large enough for the exact quotient.
    a = abs(z)
    length = max(1, a.bit_length()-s+2)
    mask = (1 << length)-1
    u = -a & mask
    step = s
    while step < length:
        u = (u+(u << step)) & mask
        step *= 2
    assert (u << s)-u == a
    return -u if z > 0 else u

def get_A(k, target=None):
    rows = {(): {(): 1}}
    scaled = {}
    for n in range(1, nmax+1):
        targets = [u for u in parts(n)
                   if target is None or
                   (len(u)<=len(target) and all(a<=b for a,b in zip(u,target)))]
        earlier = []
        for p in parts(n):
            if len(p)>4:
                continue
            v, h = p[:-1], p[-1]
            # B(v,h,u) = c'_v (q;q)_h [P_v(Y) w^h] Q_u[(Y+w)/(1-q)].
            # Split w/(1-q) into w + qw/(1-q).
            data = {}
            for r in range(1,h+1):
                prev = scaled[v,h-r] if r<h else rows[v]
                if not prev:
                    continue
                shifts = tuple(bits*k*j for j in range(h-r+1,h))
                for u in targets:
                    z = 0
                    for beta,phi in pred(u,r):
                        b = prev.get(beta,0)
                        if b:
                            z += mul(b, (bits*j for j in phi))
                    if z:
                        data[u] = data.get(u,0) + (mul(z,shifts) << (bits*k*(h-r)))
            scaled[v,h] = data

            # At the smallest possible w-power for p the branch to v has
            # coefficient 1. Other contributing eta precede p in reverse lex.
            lead = cp(p).copy()
            lead.subtract(cp(v))
            lead.subtract((j,0) for j in range(1,h+1))
            summands = [(data,lead,1)]
            for eta in earlier:
                if horizontal(eta,v):
                    e = cp(p).copy()
                    e.subtract(cp(eta))
                    e.update(psi(eta,v))
                    summands.append((rows[eta],e,-1))
            earlier.append(p)

            weights = []
            denom = Counter()
            for src,e,sign in summands:
                w = Counter()
                for (i,j),m in e.items():
                    w[k*i+j] += m
                denom |= -w
                weights.append((src,w,sign))

            numer = {}
            for src,w,sign in weights:
                w.update(denom)
                assert min(w.values(),default=0)>=0
                shifts = tuple(bits*j for j in w.elements())
                for u,z in src.items():
                    if z:
                        numer[u] = numer.get(u,0) + sign*mul(z,shifts)
            den = tuple(bits*j for j in sorted(denom.elements(),reverse=True))
            result = {}
            for u,z in numer.items():
                if z:
                    assert dominates(p,u), (p,u)
                    for s in den:
                        z = divfactor(z,s)
                    result[u] = z
            rows[p] = result
    return {p:r for p,r in rows.items() if sum(p)==15 and len(p)==4}

def degree_stat(p):
    return sum(i*a for i,a in enumerate(p))

def check(k):
    t0 = monotonic()
    rows = get_A(k)
    stats = {h:Counter() for h in (1,2,3)}
    sample = ((6,4,3,2),(4,3,3,2,2,1))
    for p,row in rows.items():
        h = p[-1]
        stats[h]["sources"] += 1
        N = sum(a*(a-1)//2 for a in p)
        diag = tuple(bits*(k*(a-j)+col(p,j)-i)
                     for i,a in enumerate(p) for j in range(1,a+1))
        assert row[p] == mul(1,diag)
        assert row[(1,)*15] == mul(1,tuple(bits*j for j in range(1,16))) << (bits*k*N)
        for u in parts(15):
            z = row.get(u,0)
            assert bool(z) == dominates(p,u), (k,p,u)
            if not z:
                stats[h]["zero_entries"] += 1
                continue
            a = unpack(z)
            for _ in range(15):
                a = list(accumulate(a))
                assert a.pop() == 0, ("nonzero division remainder",k,p,u)
            assert len(a)-1 == k*N+degree_stat(u) and a[-1]==1
            lo = next(i for i,c in enumerate(a) if c)
            stats[h]["nonzero_entries"] += 1
            stats[h]["positive_coeffs"] += sum(c>0 for c in a)
            stats[h]["internal_zeros"] += a[lo:].count(0)
            if min(a)<0:
                d = next(i for i,c in enumerate(a) if c<0)
                print("CANDIDATE, requires independent verification",p,u,k,d,a[d],flush=True)
                return False
            if (p,u)==sample:
                d = (lo+len(a)-1)//2
                print("sample",p,u,"k",k,"support endpoints",lo,len(a)-1,
                      "degree",d,"coefficient",a[d],"sum",sum(a),flush=True)
    print("k",k,"by fourth part", {h:dict(s) for h,s in stats.items()},
          "seconds",round(monotonic()-t0,2),flush=True)
    return True

for k in (2,3,7):
    elapsed = monotonic()-start
    if elapsed>85 and k!=2:
        break
    if not check(k):
        break
```
