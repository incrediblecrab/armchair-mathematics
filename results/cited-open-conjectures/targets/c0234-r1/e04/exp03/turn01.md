```python
import numpy as np

# L arm: 12 steps from [0]. R arm: 11 steps from <0>. Both end on L.
# The path number encodes the successive nonzero same-side color increments
# after the fixed first color 1, using base-four digits 0,1,2,3 for 1,2,3,4.
def endpoints(start_left, length, lo, hi):
    ids = np.arange(lo, hi, dtype=np.uint32)
    v = np.zeros((21, hi-lo), dtype=np.uint8)
    prev = v[0]
    for j in range(1, length+1):
        left = start_left ^ bool((j-1) % 2)
        w = np.empty_like(v)
        if j == 1:
            w[0] = 1
        else:
            d = ((ids >> (2*(length-j))) & 3).astype(np.uint8)
            w[0] = (prev + 1 + d) % 5
        l, r = (v, w) if left else (w, v)
        if left:
            r[1] = 0
        for i in range(2, 21):
            t = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            w[i] = (t + 5 - v[i]) % 5
            if not left and i == 2:
                l[1] = l[2]
        prev, v = v[0], w
    # Injective base-five encoding of the full level-19 left endpoint:
    # omit only coordinate 1, which equals coordinate 2.
    key = v[0].astype(np.uint64)
    for i in range(2, 20):
        key *= 5
        key += v[i]
    return key, prev, v[20]

batch = 1 << 16
nr, nl = 4**10, 4**11
rk = np.empty(nr, dtype=np.uint64)
rp = np.empty(nr, dtype=np.uint8)
rh = np.empty_like(rp)
for lo in range(0, nr, batch):
    s = slice(lo, min(nr, lo+batch))
    rk[s], rp[s], rh[s] = endpoints(False, 11, s.start, s.stop)
order = np.argsort(rk)
rk, rp, rh = rk[order], rp[order], rh[order]
# Two distinct 11-paths with the same endpoints would contradict girth >=24.
assert np.all(rk[1:] != rk[:-1])
print("distinct R-arm endpoints:", nr, flush=True)

hist = np.zeros(5, dtype=np.int64)
witness = {}
raw = 0
for lo in range(0, nl, batch):
    key, pred, height = endpoints(True, 12, lo, min(nl, lo+batch))
    pos = np.minimum(np.searchsorted(rk, key), nr-1)
    ix = np.flatnonzero(rk[pos] == key)
    raw += ix.size
    ix = ix[rp[pos[ix]] != pred[ix]]
    # Orient the circuit [0] -> <0> -> R arm -> reversed L arm.
    voltage = (rh[pos[ix]] + 5 - height[ix]) % 5
    hist += np.bincount(voltage, minlength=5)
    for h in range(5):
        if h not in witness:
            take = np.flatnonzero(voltage == h)
            if take.size:
                i = ix[take[0]]
                witness[h] = (lo + int(i), int(order[pos[i]]))

print("L paths, R paths, raw joins, compatible joins:",
      nl, nr, raw, int(hist.sum()))
print("normalized histogram V=0,1,2,3,4:", hist.tolist())
print("unnormalized histogram:",
      [16*int(hist[0])] + [4*int(hist[1:].sum())]*4)

def arm_colors(length, code):
    c = [0, 1]
    for j in range(2, length+1):
        d = (code >> (2*(length-j))) & 3
        c.append((c[-2] + 1 + d) % 5)
    return c

def check_witness(h, codes):
    a, b = arm_colors(12, codes[0]), arm_colors(11, codes[1])
    assert a[-1] == b[-1] and a[-2] != b[-2]
    colors = [0] + b + a[-2:0:-1]
    assert len(colors) == 24
    assert all(colors[i] != colors[(i+2) % 24] for i in range(24))
    walk = [[0]*21]
    residuals = []
    for j, c in enumerate(colors[1:] + [0]):
        w = [c] + [0]*20
        old = walk[-1]
        l, r = (old, w) if j % 2 == 0 else (w, old)
        for i in range(2, 21):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            w[i] = (rhs - old[i]) % 5
            if j % 2 and i == 2:
                l[1] = l[2]
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 21):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            residuals.append((l[i] + r[i] - rhs) % 5)
        walk.append(w)
    direct_V = sum((walk[j+2][0]-walk[j][0])*walk[j+1][18]
                   for j in range(0, 24, 2)) % 5
    distinct = len({(j % 2, tuple(v[:20])) for j, v in enumerate(walk[:-1])})
    assert distinct == 24 and not any(residuals)
    assert walk[-1] == [0]*20 + [h] and h == direct_V
    print("V, path IDs, L and R arm colors:", h, codes, a, b)
    print("lifted meeting vertex on R arm:", walk[12])
    print("final left vertex:", walk[-1], "; direct V:", direct_V,
          "; distinct projected vertices:", distinct,
          "; zero adjacency residuals:", len(residuals))

if witness:
    check_witness(min(witness), witness[min(witness)])
```
