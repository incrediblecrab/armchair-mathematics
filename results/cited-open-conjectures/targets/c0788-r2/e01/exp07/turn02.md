```python
from math import gcd
from collections import Counter

def equal_directions(m):
    n, M = 4*m, 8*m
    row = (1 << M) - 1
    mask = (1 << (4*M)) - 1
    starts = mask // row
    wrap = [starts * (((1 << y)-1) << (M-y)) for y in range(M)]

    def shift(bits, x, y):
        y %= M
        if y:
            t = bits & wrap[y]
            bits = ((bits ^ t) << y) | (t >> (M-y))
        x = (x % 4)*M
        if x:
            bits = ((bits << x) & mask) | (bits >> (4*M-x))
        return bits

    def grow(bits, x, y, steps):
        # Union of translates by i*(x,y), 0 <= i <= steps.
        span = 1
        while span < steps+1:
            t = min(span, steps+1-span)
            bits |= shift(bits, t*x, t*y)
            span += t
        return bits

    def pair(j, b, sign):
        out = []
        for a in range(m):
            h = 4*a - 2*b*j
            x, y = sign*j, sign*(1-2*h)
            inner = grow(shift(1,x,y), x,y, 2*m-2)
            ends = 1 | shift(1,2*m*x,2*m*y)
            for aa in range(m):
                hh = 4*aa - 2*b*(j+1)
                xx, yy = sign*(j+1), sign*(1-2*hh)
                total = grow(inner | ends, xx,yy, 2*m)
                partial = (grow(inner, xx,yy, 2*m) |
                           grow(shift(ends,xx,yy), xx,yy, 2*m-2))
                out.append((a,aa,total,partial))
        return out

    # Shear y -> y-2*b*x, so all four positive packets have fixed heights h_j.
    # Start with all n positive points, of sum (2m,0) even after the shear.
    # Remove p_j positive points and add q_j reflected points; s_j=p_j+q_j.
    # We need sum(p_j-q_j)=eps, achieved by splitting each s_j as evenly
    # as possible since its total parity is enforced by the height equation.
    # Then sum s_j*(j,1-2*h_j) must equal
    # (2m+eps*u, eps*(1-2*w_y')) in C4 x C_{8m}.
    # If some 0<s_j<2m, a partial packet realizes every horizontal lift.
    # If all s_j are endpoints, eps=1 is impossible. For eps=0 a zero
    # height requires zero or four doubled packets, both failing exact x.
    stats = Counter()
    discrepancies = []
    for b in range(m//gcd(2,m)):
        lo, hi = pair(0,b,1), pair(2,b,-1)
        hi = [(a2,a3,shift(t,2*m,0),shift(p,2*m,0)) for a2,a3,t,p in hi]
        for a0,a1,lt,lp in lo:
            for a2,a3,rt,rp in hi:
                stats["cores"] += 1
                core_zero = bool((lp & rt) or (lt & rp))
                h = [(4*a-2*b*j) % n for j,a in enumerate((a0,a1,a2,a3))]
                slope = (h[1]-h[0]) % n
                affine = 4*slope % n == 0 and all(
                    (v-h[0]-j*slope) % n == 0 for j,v in enumerate(h))
                predicted_needs_w = affine and gcd(1-2*h[0],n)==1
                if (not core_zero) != predicted_needs_w:
                    stats["discrepancies"] += 1
                    if not discrepancies:
                        discrepancies.append((b,(a0,a1,a2,a3),core_zero))
                if core_zero:
                    continue
                stats["need_w"] += 1
                # u modulo 4 suffices as v runs through all m classes:
                # changing u by 4 shifts the transformed height by -8*b.
                for u in range(4):
                    for v in range(m):
                        dy = 1-2*(2+4*v-2*b*u)
                        if not ((lp & shift(rt,u,dy)) or (lt & shift(rp,u,dy))):
                            stats["bad_augmented"] += m
                            if not stats["first_printed"]:
                                print("CANDIDATE", m,b,(a0,a1,a2,a3),u,v,flush=True)
                                stats["first_printed"] = 1
    print("equal directions: m, cores, need_w, affine-prediction mismatches,"
          " bad augmented choices =", m, stats["cores"],stats["need_w"],
          stats["discrepancies"],stats["bad_augmented"],discrepancies,flush=True)

for m in range(2,18):
    equal_directions(m)
```
