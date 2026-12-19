```python
import base64, zlib
import numpy as np

payload = "c-muNU}Rus;AD_y2xO>Z_{^ZdSjBjkv7U(mNqhoOyozxiQ2aQG_%X2h44@7N6!FgtE{txBUW{Qt8B}qYXd)|iaVri~@q;W!SuV1CWkFXzi+vvZD)w{iRvZBTZXY2"
cores = np.frombuffer(zlib.decompress(base64.b85decode(payload)), dtype="<u2").reshape(-1, 12).tolist()
G = np.zeros((1, 1), dtype=np.int16)
for _ in range(7):
    blocks = [G + i*len(G) for i in range(3)]
    G = np.block([[blocks[(i+j) % 3] for j in range(3)] for i in range(3)])
n = len(G)
ids = np.arange(n)
neg = G.diagonal().copy()
minus_z = G[:, neg].copy()

def sigma(seq):
    s = 0
    for v in seq:
        s = int(G[s, v])
    return s

def indexed(seq):
    dp = np.zeros((16, n), dtype=np.int64)
    dp[0, 0] = 1
    for v in seq:
        dp[1:] += dp[:-1][:, G[neg[v]]]
    return int(dp[15, 0])

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

dims = []
for j in range(7):
    w = 3**j
    lo, mi, hi = [bits(ids // w % 3 == i) for i in range(3)]
    dims.append((w, lo, mi, hi))
shifts = []
for x in range(n):
    steps = []
    for w, lo, mi, hi in dims:
        t = x // w % 3
        if t == 1:
            steps.append((lo | mi, w, hi, 2*w))
        if t == 2:
            steps.append((lo, 2*w, mi | hi, w))
    shifts.append(steps)

def translate(mask, x):
    for left, dl, right, dr in shifts[x]:
        mask = ((mask & left) << dl) | ((mask & right) >> dr)
    return mask

def reflect(mask):
    for w, lo, mi, hi in dims:
        mask = (mask & lo) | ((mask & mi) << w) | ((mask & hi) >> w)
    return mask

def pair(E, Z):
    if E.bit_count() <= Z.bit_count():
        rest = E
        while rest:
            lb = rest & -rest
            rest ^= lb
            d = lb.bit_length()-1
            targets = translate(E, d) & Z & ~(1 << int(neg[d]))
            if targets:
                z = (targets & -targets).bit_length()-1
                return d, int(G[z, neg[d]])
    else:
        rev = reflect(E)
        while Z:
            lb = Z & -Z
            Z ^= lb
            z = lb.bit_length()-1
            choices = E & translate(rev, z) & ~(1 << int(neg[z]))
            if choices:
                d = (choices & -choices).bit_length()-1
                return d, int(G[z, neg[d]])
    return None

# Test the bit permutations against coordinatewise group addition.
probe = (ids % 17 < 3)
for x in [0, 1, 2, 243, 729, 1458, 1931, 2186]:
    assert translate(bits(probe), x) == bits(probe[G[neg[x]]])
assert reflect(bits(probe)) == bits(probe[neg])

tot = [0]*5
for idx, U in enumerate(cores):
    R = np.zeros((16, n), dtype=bool)
    R[0, 0] = True
    for v in U + U:
        R[1:] |= R[:-1][:, G[neg[v]]]
    s = int(neg[G[729, sigma(U)]])
    counts = [(n*n - (n if s == 0 else 3*n))//6, 0, 0, 0, 0]
    if not R[15, 0] and not R[12, neg[s]]:
        # When a+b+c=s, the complement of singleton v inside A sums to s-v.
        ok = ~R[14, neg] & ~R[13, G[neg[s]]]
        vertices = np.flatnonzero(ok)
        M = {}
        for h in (1, 2):
            fixed = (~R[15-h, neg]) & (~R[12-h, minus_z[neg[s]]])
            M[h] = [bits(fixed & ~R[14-h, minus_z[neg[v]]] &
                         ~R[13-h, minus_z[G[neg[s], v]]]) for v in range(n)]
        m1, m2 = M[1], M[2]
        for ai, a in enumerate(vertices.tolist()):
            bs = vertices[ai+1:]
            cs = G[G[s, neg[a]], neg[bs]]
            keep = (cs > bs) & ok[cs]
            bs, cs = bs[keep], cs[keep]
            counts[1] += len(bs)
            for b, c in zip(bs.tolist(), cs.tolist()):
                E = (m1[a] & m1[b] & m1[c]) & ~((1 << a) | (1 << b) | (1 << c))
                if not (E & (E-1)):
                    continue
                counts[2] += 1
                Z = m2[a] & m2[b] & m2[c]
                if not Z:
                    continue
                counts[3] += 1
                de = pair(E, Z)
                if de is not None:
                    d, e = de
                    S = U + U + [a, b, c, d, e]
                    assert len(S) == 29 and len({a,b,c,d,e}) == 5
                    value = indexed(S)
                    print("HIT U", U, "A,d,e", [a,b,c,d,e], "indexed_N15", value, flush=True)
                    assert value == 0
                    raise SystemExit
    tot = [a+b for a,b in zip(tot, counts)]
    print("core", idx, U, "sumA", s, "sizes_R10_to_R15",
          R[10:].sum(axis=1).tolist(), "all_triples,E0,E1_ge2,E2_nonempty,hits", counts, flush=True)
print("totals", tot)

# Sharp positive control with exactly five odd multiplicities.
U = [0]*7 + [1,3,9,27,81]
single = [0,243,244,729,730]
print("control U", U, "singletons", single, "indexed_N15", indexed(U+U+single))
```
