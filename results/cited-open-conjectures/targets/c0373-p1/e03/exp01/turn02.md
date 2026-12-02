```python
from decimal import Decimal as D, localcontext, ROUND_CEILING
from mpmath import mp

mp.dps = 100
depth = 16
rows = (301, 310, 320, 333, 343, 350, 361, 375, 390, 400)

def horner(a, h):
    y = a[-1]
    for c in reversed(a[:-1]):
        y = y*h + c
    return y

def make_logF_table():
    start, order = 40, 84
    q, p = (D(mp.nstr(mp.airyai(start, derivative=j), 100)) for j in (0, 1))
    g = D(0)  # log F(s) relative to log F(start); masses share one positive scale.
    table = {}
    h = -D(1)/8
    for ix in range(8*start, -8*16-1, -1):
        x = D(ix)/8
        a, sq = [q, p], []
        for j in range(order-1):
            sq.append(sum(a[i]*a[j-i] for i in range(j+1)))
            cube = sum(sq[i]*a[j-i] for i in range(j+1))
            a.append((x*a[j] + (a[j-1] if j else 0) + 2*cube)
                     / ((j+1)*(j+2)))
        # (log F)' = H_0 and (log F)'' = -q^2.
        b = [g, p*p-x*q*q-q**4] + [
            -v/((j+1)*(j+2)) for j, v in enumerate(sq)]
        table[ix] = b
        g = horner(b, h)
        q, p = horner(a, h), horner([j*a[j] for j in range(1, len(a))], h)
    return table

with localcontext() as ctx:
    ctx.prec = 100
    table = make_logF_table()

    def logF(s):
        ix = int((8*s).to_integral_value(rounding=ROUND_CEILING))
        return mp.mpf(str(horner(table[ix], s-D(ix)/8)))

    best = [None]*depth
    failures = []
    comparisons = [0]*depth
    for n in rows:
        center = 2*D(n).sqrt()
        h = 1/(D(n).ln()/6).exp()
        core = [k for k in range(1+depth, n-depth+1)
                if -12 <= (D(k)-D("0.5")-center)*h <= 16]
        lo, hi = core[0]-depth, core[-1]+depth
        g = [logF((D(k)-center)*h) for k in range(lo-1, hi+1)]
        assert all(u < v for u, v in zip(g, g[1:]))
        loga = [v + mp.log(-mp.expm1(u-v)) for u, v in zip(g, g[1:])]
        hm = mp.mpf(str(h))
        for t in range(1, depth+1):
            # For positive preceding masses, L is negative exactly when d < 0.
            ds = [2*b-a-c for a, b, c in zip(loga, loga[1:], loga[2:])]
            lo += 1
            for k in core:
                d = ds[k-lo]
                metric = d/((1 << (t-1))*hm**2)
                rec = (metric, n, k, (D(k)-D("0.5")-center)*h, d)
                if best[t-1] is None or rec[:3] < best[t-1][:3]:
                    best[t-1] = rec
                comparisons[t-1] += 1
            bad = [(n, lo+i, t, mp.nstr(d, 18))
                   for i, d in enumerate(ds) if d <= 0]
            if bad:
                failures.extend(bad)
                break
            loga = [2*b+mp.log(-mp.expm1(-d)) for b, d in zip(loga[1:-1], ds)]

print("sampled TW masses only; t, core tests, least normalized log(B^2/AC), "
      "n, k, centered s, log(B^2/AC)")
for t, rec in enumerate(best, 1):
    if rec is not None:
        metric, n, k, s, d = rec
        print(t, comparisons[t-1], mp.nstr(metric, 16), n, k,
              f"{s:.9f}", mp.nstr(d, 12))
print("nonpositive sites, including stencil halo:", failures[:30],
      "total:", len(failures))
if not failures:
    print("exact LIS control stencil(s) selected at depths 1 and 16:",
          sorted({(best[j][1], best[j][2], depth) for j in (0, depth-1)}))
```
