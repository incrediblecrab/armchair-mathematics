```python
from fractions import Fraction
from math import isqrt

# Each cell consists of identical vertices with the same parent cell.
# mult[i] is the number of children of cell i's type per parent.
def operator(parent, mult):
    count, depth = [1], [0]
    for i in range(1, len(parent)):
        p = parent[i]
        count.append(count[p] * mult[i])
        depth.append(depth[p] + 1)
    moment = [a*d for a,d in zip(count, depth)]
    n = sum(count)

    def apply(x):
        mass = x.copy()
        for i in range(len(x)-1, 0, -1):
            mass[parent[i]] += mult[i] * mass[i]
        y = [sum(w*v for w,v in zip(moment, x))]
        for i in range(1, len(x)):
            # Crossing this edge shortens distances to the child side by one
            # and lengthens all other distances by one.
            y.append(y[parent[i]] + mass[0] - 2*mass[i])
        return y

    return n, len(parent), apply

def regular(b, h, deficiency, kind):
    branching = [b+1] + [b]*(h-1)
    branching[0 if kind == "root" else h-2] -= deficiency
    return operator([-1] + list(range(h)), [1] + branching)

def complete(b, n):
    H, width, total = 0, 1, 1
    while total < n:
        width *= b+1 if H == 0 else b
        H += 1
        total += width
    par, mult = [-1], [1]
    caps = [b**i for i in range(H)]
    def child(p, m):
        par.append(p)
        mult.append(m)
        return len(par)-1
    def fill(p, j, last):
        if j == 1:
            if last:
                child(p, last)
            return
        d = b+1 if p == 0 else b
        cap = caps[j-1]
        q, rem = divmod(last, cap)
        for m, k in ((q, cap), (int(rem != 0), rem), (d-q-int(rem != 0), 0)):
            if m:
                fill(child(p, m), j-1, k)
    fill(0, H, n-total+width)
    result = operator(par, mult)
    assert result[0] == n
    return result

def band(op, scale, h):
    n, cells, apply = op
    x = [1]*cells
    bits = scale.bit_length() + h.bit_length() + 40
    for _ in range(100):
        y = apply(x)
        low = high = 0
        for i in range(1, cells):
            if y[i]*x[low] < y[low]*x[i]:
                low = i
            if y[i]*x[high] > y[high]*x[i]:
                high = i
        lo = scale*y[low]//(n*x[low])
        hi = -((-scale*y[high])//(n*x[high]))
        if hi-lo <= 2:
            return lo, hi
        # The next test vector may be rounded; the bounds above never are
        # rounded inward and apply to the uncompressed distance matrix.
        shift = max(0, y[0].bit_length()-bits)
        x = [max(1, v >> shift) for v in y]
    raise ArithmeticError(("bounds failed to tighten", cells, scale))

# Independently reproduce the earlier 31-vertex enclosure before extending.
trial = regular(2, 4, 1, "root")
for op, ref in [(trial, (5165203,5165204)),
                (complete(2,trial[0]), (4856089,4856090))]:
    lo, hi = band(op, 2**24, 4)
    assert lo <= 16*ref[1] and hi >= 16*ref[0]

unit = 2**18
stats = {kind: [0, None, None] for kind in ("root", "fringe")}
unresolved = []
largest = 0
for b in (2, 3, 8, 16, 32, 64, 256, 4096, 2**20, 10**9, 10**18):
    heights = [3, 4, 12, 24, 48] if b <= 4096 else [3, 4, 12, 24]
    if b <= 16:
        heights += [96]
    for h in heights:
        if b <= 16 and h <= 12:
            continue  # already certified in the first sweep
        for d in sorted({k for k in (1, 2, isqrt(b), b//2, b-2, b-1) if 1 <= k < b}):
            for kind in stats:
                T = regular(b, h, d, kind)
                n = T[0]
                C = complete(b, n)
                scale = b*b*unit
                cl,ch = band(C, scale, h)
                tl,th = band(T, scale, h)
                key = (b, h, b+(kind=="root")-d)
                if th < cl:
                    print("COUNTEREXAMPLE", kind, "(b,h,r)", key, "n", n,
                          "T upper", Fraction(n*th,scale),
                          "separator", Fraction(n*(th+cl),2*scale),
                          "C lower", Fraction(n*cl,scale), flush=True)
                    raise SystemExit
                gap = (tl-ch, th-cl)  # units 2^-18 for b^2*(rho_T-rho_C)/n
                if gap[0] <= 0:
                    unresolved.append((kind, key, gap))
                row = (*gap, key)
                s = stats[kind]
                s[0] += 1
                if s[1] is None or row < s[1]:
                    s[1] = row
                if s[2] is None or (row[0]*s[2][2][0]**2 < s[2][0]*b*b):
                    s[2] = row
                largest = max(largest,n)
                if d == 1 and (b,h) in ((2,96),(32,3),(4096,3),(10**18,3),(10**18,24)):
                    print("sample", kind, "(b,h,r)", key,
                          "scaled gap endpoints / 2^18:", gap, flush=True)
print("new comparisons, least scaled lower gap, least unscaled lower gap:", stats)
print("largest order has", len(str(largest)), "digits; unresolved:", unresolved[:10],
      "total unresolved", len(unresolved))
```
