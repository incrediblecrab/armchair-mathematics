```python
from pathlib import Path
from time import monotonic
import base64, json, runpy

work = Path("/tmp/lis262400-0093u5of")
if (work / "filter.py").is_file():
    chunk = runpy.run_path(str(work / "filter.py"))["chunk"]
else:
    from mpmath import iv
    iv.prec = 5120
    n, M, T = 262400, 16384, 3200
    root, base = iv.sqrt(n), iv.exp(-iv.mpf(n))
    tail = iv.mpc([0, 2], [-1, 1])
    assert 2*n < (T+1)**2

    def endpoint(raw, upper):
        sign, man, exp, bc = raw
        assert bc >= 0
        v, e = (-man if sign else man), exp+224
        if e >= 0:
            return v << e
        return -((-v) >> -e) if upper else v >> -e

    def chunk(t, last):
        assert t == last
        u = iv.pi*t/M
        s = root*iv.mpc(iv.cos(u), iv.sin(u))
        z, si = s*s, iv.mpc(s.real, -s.imag)/n
        a = b = tail
        for j in range(T, 0, -1):
            a = 1+z*a/(j*j)
            b = 1+z*b/(j*(j+1))
        old, r, R, F = iv.mpc(1), s*b/a, a, base
        phase = iv.pi*(2*((n*t) % M))/M
        c, d = iv.cos(phase), iv.sin(phase)
        lows, width = [], 0
        for j in range(1, 1041):
            G = F*R
            if j >= 1015:
                w = G-F
                v = (2 if t else 1)*(c*w.real+d*w.imag)
                l, h = v._mpi_
                x, y = endpoint(l, False), endpoint(h, True)
                assert x <= y
                lows.append(x)
                width = max(width, y-x)
            if j < 1040:
                g = 1-r*r
                R = R*g
                old, r = r, j*(r*si)/g-old
            F = G
        return lows, width

state = work / "sum.json"
if state.is_file():
    end, lo, width = json.loads(state.read_text())
    assert end == 11 and len(lo) == 26
    first = 0
else:
    first, end, lo, width = 12, 11, [0]*26, 0

start = monotonic()
for t in range(12, 32):
    v, w = chunk(t, t)
    lo = [a+b for a, b in zip(lo, v, strict=True)]
    width += w
    end = t
    if monotonic()-start >= 32:
        break

if first == 0:
    tmp = state.with_suffix(".next")
    tmp.write_text(json.dumps([end, lo, width]))
    tmp.replace(state)

# Portable backup: 26 signed big-endian lower endpoints at scale 2^144,
# each with the same rigorous upper-minus-lower allowance.
shift = 224-144
low144 = [x >> shift for x in lo]
width144 = max(-((-(x+width)) >> shift)-y for x, y in zip(lo, low144))
blob = b"".join(y.to_bytes(20, "big", signed=True) for y in low144)
print("angles", first, end, "seconds", round(monotonic()-start, 1),
      "width at scale 2^224", width)
print("checkpoint144", first, end, width144, base64.b64encode(blob).decode())
```
