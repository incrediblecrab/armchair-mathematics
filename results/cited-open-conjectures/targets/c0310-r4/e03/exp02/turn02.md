```python
from math import factorial, prod
from collections import defaultdict
from functools import lru_cache

# Same rectangular shapes; test the whole minor, not only its first r coefficients.
families = {
    "s=0": [(r, 0) for r in range(2, 33)],
    "s=r": [(r, r) for r in range(2, 17)],
    "s=r^2": [(r, r*r) for r in range(2, 9)],
}
owner = {p: name for name, ps in families.items() for p in ps}
S = {(r,s): r*(s+r-1) for r,s in owner}
samples = defaultdict(list)
stats = defaultdict(list)

def exactdiv(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

@lru_cache(None)
def schedule(active):
    R = max(r for r,s in active)
    shifts = [set() for _ in range(R+1)]
    for r,s in active:
        shifts[r].add(s)
    for h in range(R, 1, -1):
        for s in shifts[h]:
            shifts[h-1].update((s, s+1, s+2))
    return tuple(tuple(sorted(a)) for a in shifts)

def values(active, z):
    levels = schedule(active)
    # At (a,b)=(z+1,z), f_n is a rising factorial of length n.
    prev = {n: prod(range((n+1)*z+1, (n+1)*z+n+1)) for n in levels[1]}
    old = {}
    out = {}
    for h in range(2, len(levels)):
        cur = {}
        for s in levels[h]:
            num = prev[s]*prev[s+2] - prev[s+1]**2
            cur[s] = num if h == 2 else exactdiv(num, old[s+2])
        for r,s in active:
            if r == h:
                out[r,s] = cur[s]
        old, prev = prev, cur
    return out

def ordinary_coefficients(row, degree):
    m, odd = divmod(degree, 2)
    # D(a,b)=(a+b)^odd sum_h c_h (ab)^h (a-b)^(2m-2h).
    # At consecutive arguments the remaining interpolation nodes are z(z+1).
    row = [exactdiv(v, 2*z+1) if odd else v for z,v in enumerate(row)]
    diag = [row[0]]
    for k in range(1, m+1):
        row = [exactdiv(row[i+1]-row[i], k*(2*i+k+1))
               for i in range(len(row)-1)]
        diag.append(row[0])
    c = [diag[m]]
    for i in reversed(range(m)):
        u = i*(i+1)
        c = ([diag[i]-u*c[0]] +
             [c[h-1]-u*c[h] for h in range(1,len(c))] + [c[-1]])
    d = [0]*(m+1)
    for h,ch in enumerate(c):
        w = 1
        for j in range(m-h+1):
            d[h+j] += ch*w
            w = -w*(2*(m-h)-j)//(j+1)
    if odd:
        d = [d[0]] + [x+y for x,y in zip(d,d[1:])]
    return d

def check_at_one(r,s):
    A = [[(n+1)**n for n in range(s+i,s+i+r)] for i in range(r)]
    prev = 1
    for i in range(r-1):
        p = A[i][i]
        for j in range(i+1,r):
            for k in range(i+1,r):
                A[j][k] = exactdiv(p*A[j][k]-A[j][i]*A[i][k], prev)
        prev = p
    return A[-1][-1]

for z in range(max(S.values())//2+1):
    active = tuple(p for p in owner if z <= S[p]//2)
    for p,v in values(active,z).items():
        samples[p].append(v)
        r,s = p
        deg = S[p]
        if z != deg//2:
            continue
        d = ordinary_coefficients(samples.pop(p), deg)
        assert d[0] == prod(factorial(i)*factorial(s+i) for i in range(r))
        assert 2*sum(d) - (d[-1] if deg%2 == 0 else 0) == check_at_one(r,s)
        for k,dk in enumerate(d):
            if dk < 0:
                print("COUNTEREXAMPLE r,s,I,J,S,k,d_k =",r,s,list(range(r)),
                      list(range(s,s+r)),deg,k,dk,flush=True)
                raise SystemExit
        rises = sum(a<b for a,b in zip(d,d[1:]))
        stats[owner[p]].append((deg+1, len(d), sum(x>0 for x in d), rises))
        if p in ((6,0),(16,0),(24,0),(32,0),(16,16),(8,64)):
            # Use an exact rational interval rather than printing thousand-digit integers.
            lo = 10**8*d[-1]//d[-2]
            print("r,s,S =", r,s,deg, "positive through center =", all(x>0 for x in d),
                  "floor(10^8*d_center/d_previous) =",lo,flush=True)
            if p == (6,0):
                print("r=6,s=0: d_6 =",d[6],"d_15 =",d[15],flush=True)

for name,rows in stats.items():
    print(name, "minors =",len(rows),
          "full coefficients, independent coefficients, positive independent, strict rises =",
          tuple(map(sum,zip(*rows))), flush=True)
```
