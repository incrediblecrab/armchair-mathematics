```python
from pathlib import Path
from math import comb
from time import monotonic
import pickle

work = Path("/tmp/chow-mask-sedszhhd")
states, tops = pickle.loads((work / "states.pkl").read_bytes())
targets = {(d, n, m): (d - n + 4, k)
           for (n, m), k in tops.items() for d in (28, 41)}
wanted = set(targets.values())
max_h = max(h for h, k in wanted)

# [h choose i]_2 choices for the kernel intersection of a subflat.
gauss = [[1]]
for h in range(1, max_h + 1):
    old = gauss[-1]
    gauss.append([1] + [old[i-1] + (old[i] << i) for i in range(1, h)] + [1])

# A transition polynomial evaluated at 2^(h-i) counts lifts per
# choice of kernel intersection. Include the same state only if i<h.
trans = []
for k, (p, dense, terms) in enumerate(states):
    rows = []
    for m in range(max_h + 1):
        weights = {}
        for j, e, c in terms:
            if j == -1:
                if not m:
                    continue
                j = k
            elif not m:
                assert j < k
            weights[j] = weights.get(j, 0) + (c << (e*m))
        assert all(w >= 0 for w in weights.values())
        all_sub = [(j, w) for j, w in weights.items() if w]
        rows.append((all_sub, [(j, w) for j, w in all_sub if states[j][1]]))
    trans.append(rows)

# Pack only linear combinations of polynomials. A rank-r binary flat
# has <2^(r(r+1)/2) maximal flags. Every chain extends to one; summing
# absolute K-chain weights costs at most another 2^(2r+1), also for
# chains with a marked last proper flat. Thus balanced slots cannot carry.
width = 1280
assert 45*46//2 + 2*45 + 2 < width-1
half = 1 << (width-1)
digit_mask = 2*half-1

def pack(coeff):
    v = 0
    for c in reversed(coeff):
        v = (v << width) + c
    return v

def unpack(v, length):
    coeff = []
    for _ in range(length):
        c = ((v + half) & digit_mask) - half
        coeff.append(c)
        v = (v-c) >> width
    assert v == 0
    return coeff

def gamma(H):
    n = len(H)-1
    rem = H[:]
    G = []
    for j in range(n//2+1):
        g = rem[j]
        G.append(g)
        for t in range(n-2*j+1):
            rem[j+t] -= g*comb(n-2*j,t)
    assert not any(rem)
    return tuple(G)

signed_F = []
answers = {}
start = monotonic()
for h in range(max_h+1):
    row = [0]*len(states)
    signed_F.append(row)
    for k, (p, dense, _) in enumerate(states):
        r = h+p
        if r > 45 or (h and not dense):
            continue
        if not r:
            row[k] = 1
            continue
        total = 0
        for i in range(h+1):
            src = signed_F[i]
            pairs = trans[k][h-i][int(i != 0)]
            total += gauss[h][i] * sum(w*src[j] for j,w in pairs)

        # A = sum_{Y<X} (-1)^gap F_Y, F=K^{-1}.
        # (1-x)F_X = -A + x^(r+1)A(1/x), by F K = identity
        # and palindromicity of F_Y. H*_X = F_X + x^r A(1/x).
        A = unpack(-total if r&1 else total, r) + [0,0]
        F = []
        last = 0
        for j in range(r+1):
            last += A[r+1-j] - A[j]
            F.append(last)
        assert F == F[::-1] and min(F) >= 0
        row[k] = (-1 if r&1 else 1)*pack(F)
        if (h,k) in wanted:
            H = [v+A[r-j] for j,v in enumerate(F)]
            assert H[-1] == 0 and H[:-1] == H[-2::-1]
            answers[h,k] = gamma(H[:-1])
    if h % 10 == 0:
        print("kernel dimension", h, "seconds", round(monotonic()-start,1), flush=True)

G = {key: answers[val] for key,val in targets.items()}
for d in (28,41):
    for m,n,c in ((0,4,0),(3,6,1),(15,5,1),(255,4,1)):
        assert G[d,7,m] == G[d,n,c]
    for m in (0,1,3,7,15,23,31,63,127,255):
        g = G[d,7,m]
        assert len(g)-1 == (d+3)//2 and min(g)>0
    print("d",d,"four coefficientwise control matches; plane == tetrahedron:",
          G[d,7,15] == G[d,7,23], flush=True)
(work/"gamma.pkl").write_bytes(pickle.dumps(G))
print("saved", len(G), "exact Gamma vectors")
```
