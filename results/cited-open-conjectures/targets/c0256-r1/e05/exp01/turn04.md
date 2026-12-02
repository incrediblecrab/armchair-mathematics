```python
from time import monotonic

# Independent, SAT-free certificates for the five negative ratio classes.
# Dilate both steps by u, then write each residue as column + row*(256/h).
cases = [(3, 1, 1), (25, 5, 2), (37, 7, 1), (43, 3, 2), (87, 3, 1)]

def strip(r, u, h):
    n = 256 // h
    steps = []
    for t in (u, u*r):
        t %= 256
        if t % n > n//2:
            t = -t % 256
        steps.append((t % n, t // n))
    width = 2*max(s for s, twist in steps)
    keep = (1 << (width*h))-1
    rowmask = (1 << h)-1

    # Extend columns periodically in the integer column coordinate: cell
    # (i,b) represents i+b*n mod 256, even when i is outside [0,n).
    # After n columns the row labels may swap but the column counts repeat.
    # Rotate to a minimum of the prefix discrepancy of those counts, making
    # 256*count >= 161*h*length on every prefix, including lengths > n.
    # A state stores the last 'width' column masks, newest in its low bits.
    # With the same state only the largest admissible prefix count matters.
    states = {0: 0}
    peak = 1
    t0 = monotonic()
    for length in range(1, 4097):
        need = (161*h*length+255)//256
        nxt = {}
        for state, count in states.items():
            forbidden = 0
            for s, twist in steps:
                old = (state >> (h*(2*s-1))) & rowmask
                mid = (state >> (h*(s-1))) & rowmask
                if twist:
                    assert h == 2 and twist == 1
                    mid = ((mid << 1) & rowmask) | (mid >> 1)
                # With h<=2 the first and last row of the triple coincide.
                forbidden |= old & mid
            choices = rowmask & ~forbidden
            v = choices
            while True:
                k = count+v.bit_count()
                if k >= need:
                    z = ((state << h) | v) & keep
                    if k > nxt.get(z, -1):
                        nxt[z] = k
                if not v:
                    break
                v = (v-1) & choices
        if not nxt:
            return steps, length, peak, "EMPTY"
        states = nxt
        peak = max(peak, len(states))
        if monotonic()-t0 > 35:
            return steps, length, peak, "BUDGET"
    return steps, length, peak, "SURVIVED RELAXATION"

for r, u, h in cases:
    steps, length, peak, result = strip(r, u, h)
    print("ratio", r, "u", u, "rows", h, "steps", steps, "prefix length", length,
          "peak states", peak, result, flush=True)
```
