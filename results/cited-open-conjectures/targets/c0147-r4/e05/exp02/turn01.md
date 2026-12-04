```python
from collections import Counter
from functools import cache
from itertools import product

def search(k, D=80):
    mu = (2*k + 2, *range(k + 2, 0, -1))
    top = tuple(sum(w >= j for w in mu) for j in range(1, mu[0] + 1))
    n = sum(mu)
    targets = [(h-s, s) for h in (k+6, k+7) for s in (3, 4)]
    # Terms (y-degree, z-degree, sign) of (1-y)(1-z)(y-z).
    alt = ((1,0,1), (0,1,-1), (2,0,-1), (0,2,1), (2,1,1), (1,2,-1))
    needs = {(r+1-i, s-j) for r,s in targets for i,j,_ in alt}

    def apply(a, factors, shift=0):
        # q^shift * a * product (1-q^e)^m, exactly modulo q^(D+1).
        if shift > D:
            return [0]*(D+1)
        b = a[:D+1-shift]
        for e,m in factors:
            assert e > 0
            if e >= len(b):
                continue
            if m > 0:
                for _ in range(m):
                    for i in range(len(b)-1, e-1, -1):
                        b[i] -= b[i-e]
            else:
                for _ in range(-m):
                    for i in range(e, len(b)):
                        b[i] += b[i-e]
        return [0]*shift + b

    @cache
    def hooks(shape):
        # Numerator and denominator exponents of b_shape at (Q,T)=(q^k,q).
        return {(i,j): (k*(w-j)+leg+1, k*(w-j+1)+leg)
                for i,w in enumerate(shape) for j in range(1,w+1)
                for leg in [sum(v >= j for v in shape[i+1:])]}

    @cache
    def children(outer):
        lower = outer[1:] + (0,)
        return tuple(tuple(w for w in row if w)
                     for row in product(*(range(v,w+1) for v,w in zip(lower,outer))))

    @cache
    def strip(outer, inner):
        padded = inner + (0,)*(len(outer)-len(inner))
        touched = {j for u,v in zip(outer,padded) for j in range(v+1,u+1)}
        f = Counter()
        for i,(u,v) in enumerate(zip(outer,padded)):
            if u == v:
                continue
            for j in range(1,v+1):
                if j not in touched:
                    # Monic P branching: b_inner / b_outer on R minus C.
                    a,b = hooks(inner)[i,j]
                    c,d = hooks(outer)[i,j]
                    f[a] += 1
                    f[b] -= 1
                    f[c] -= 1
                    f[d] += 1
        return tuple((e,m) for e,m in f.items() if m)

    def add(table, key, a):
        if key in table:
            table[key] = [x+y for x,y in zip(table[key],a)]
        else:
            table[key] = a

    states = {(top,0): [1]+[0]*D}
    letters = [(z,p) for z in (True,False) for p in reversed(range(k))]
    for step,(is_z,p) in enumerate(letters,1):
        nxt = {}
        for (outer,z),a in states.items():
            for inner in children(outer):
                if len(inner) > 3*k-step:
                    continue
                total = n-sum(inner)
                if total + sum(inner[k:]) > k+7:
                    continue
                d = sum(outer)-sum(inner)
                zz = z + (d if is_z else 0)
                if is_z:
                    if zz + sum(inner[2*k:]) > 4:
                        continue
                elif not any(v == zz and u >= total-zz+sum(inner[k:]) for u,v in needs):
                    continue
                if step == 2*k and (total-zz,zz) not in needs:
                    continue
                add(nxt, (inner,zz), apply(a, strip(outer,inner), p*d))
        states = nxt

    mono = {}
    for (eta,z),a in states.items():
        assert len(eta) <= k
        # Principal specialization of P_eta: evaluation product divided by c_eta.
        f = Counter()
        for (i,j),(c,_) in hooks(eta).items():
            f[k*j-i] += 1  # i is zero-based
            f[c] -= 1
        shift = sum(i*w for i,w in enumerate(eta))
        add(mono, (n-sum(eta)-z,z), apply(a, f.items(), shift))

    norm = Counter(c for c,_ in hooks(top).values())
    norm[1] -= n
    zero = [0]*(D+1)
    print("k, mu, mu', n, cutoff:", k, mu, top, n, D, flush=True)
    for r,s in targets:
        a = zero.copy()
        for i,j,sign in alt:
            b = mono.get((r+1-i,s-j), zero)
            a = [x+sign*y for x,y in zip(a,b)]
        a = apply(a, norm.items())
        first = next((i for i,x in enumerate(a) if x), None)
        neg = [(i,x) for i,x in enumerate(a) if x < 0]
        print({"lambda_prime": (n-r-s,r,s), "first_degree": first,
               "first_five_from_onset": [] if first is None else a[first:first+5],
               "min_0_to_cutoff": min(a),
               "min_onset_to_cutoff": None if first is None else min(a[first:]),
               "coefficient_at_cutoff": a[-1], "first_negative": neg[:1]},
              flush=True)

for k in (3,4):
    search(k)
```
