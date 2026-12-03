```python
from math import gcd, isqrt, prod
from shutil import which
from sympy import integer_nthroot, primerange

print("Native sieve compiler:", which("g++") or which("clang++"), flush=True)
for k, H in [(13, 56), (14, 69)]:
    r = k - 11
    den = 128
    num = isqrt(den**2 * (k-1) * (k-r) // r) + 1 - den
    assert (num + den)**2 * r >= den**2 * (k-1) * (k-r)
    for kap in (1, 2):
        cap = int(integer_nthroot(H**den * (2*H//kap)**num // kap**den, den)[0])
        # Five remaining weights: allow the ineffective 2-coordinate of weight 1.
        cmin = prod([1, 3, 5, 7, 11])
        tmax = int(integer_nthroot(cap // cmin, 5)[0])
        wmax = 2*H*tmax//kap
        base = {1: 2}
        for p in primerange(2, wmax+1):
            v = p
            while v <= wmax:
                base[v] = p
                v *= p
        weights = sorted(base)
        tlist = [t for t in weights if t <= tmax and (kap == 1 or t % 2)]
        pairs = assignments = 0
        for t in tlist:
            for w in weights:
                if w > min(2*H*t//kap, cap//(t**4*cmin)):
                    break
                if w <= t or base[w] == base[t] or (kap == 2 and w % 2 == 0):
                    continue
                pairs += 1
                lim = 2*H*t//(kap*w)
                assignments += sum(lim//m for m in range(1, lim+1))
        print(dict(k=k, H=H, kappa=kap, exponent=f"{num}/{den}", P_cap=cap,
                   t_cap=tmax, omitted_weight_values=len(tlist),
                   distance_four_w_t_pairs=pairs, w_t_m_n_assignments=assignments),
              flush=True)
    inds = [i for i in range(H+1) if isqrt(1+24*i)**2 == 1+24*i]
    print("benchmark", H+1, len(inds), inds, flush=True)
```
