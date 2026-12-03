```python
from itertools import combinations_with_replacement, permutations, product
from functools import cache, lru_cache
from collections import Counter
from math import comb, prod
import base64, hashlib, json, zlib
import numpy as np

# Rebuild in this process; no files from earlier runs are required.
Z, P, groups = [], [], [[] for _ in range(30)]
for v in combinations_with_replacement(range(8), 7):
    n = sum(v)
    if n <= 29:
        groups[n].append(len(Z))
        Z.append(v[::-1])
        P.append(sum(comb(c, 2) for c in v))

BAD = -1000
def row_dp(labels):
    caps = np.asarray(labels, dtype=np.int16)
    d = np.full((len(caps), 15, 7), BAD, dtype=np.int16)
    d[:, 0, 0] = 0
    for b in range(7):
        c = caps[:, b, None, None]
        old, d = d, d.copy()
        for k in range(1, int(c.max()) + 1):
            v = np.roll(old[:, :-k], k*b, axis=2) + k*(c-k)
            np.maximum(d[:, k:], np.where(c >= k, v, BAD), out=d[:, k:])
        d[d < 0] = BAD
    return d

H = np.empty((len(Z), 15, 7), dtype=np.int8)
for i, z in enumerate(Z):
    # This normalization is used ONLY to bound cardinalities, not residues.
    # An affine coordinate change permutes the sums at each fixed length.
    d = row_dp([z[:2]+p for p in set(permutations(z[2:]))])
    for s in range(7):
        H[i, :, s] = (d >= s).sum(axis=2).min(axis=0)
H[H == 0] = -20

low = np.array([(1 << m)-1 for m in range(8)], dtype=np.uint8)
high = np.array([127 ^ ((1 << (7-m))-1) for m in range(8)], dtype=np.uint8)

@cache
def signatures(n, m, right):
    ids = list(product(groups[n], groups[m]))
    result = []
    for pos in range(0, len(ids), 256):
        block = ids[pos:pos+256]
        ii, jj = np.array(block).T
        X, Y = H[ii], H[jj]
        best = np.full((len(block), 2, 8, 7), -20, dtype=np.int8)
        for t in range(min(n, 14)+1):
            for u in range(t % 2, min(m, 14-t)+1, 2):
                out = best[:, t % 2, (t+u)//2]
                for s in range(7):
                    v = X[:, t, s, None] + Y[:, u, :7-s] - 1
                    np.maximum(out[:, s:], v, out=out[:, s:])
        best = best.clip(0, 7)
        masks = high[best[:, :, ::-1, ::-1]] if right else low[best]
        for (i, j), mask in zip(block, masks):
            result.append((i, j, P[i]+P[j], int.from_bytes(mask.tobytes(), "little")))
    return result

profiles = eligible = cut = 0
remaining = []
for a in range(8):
    for b in range(a, (29-a)//3+1):
        for c in range(b, (29-a-b)//2+1):
            e = 29-a-b-c
            profiles += 1
            need = (sum(comb(n, 2) for n in (a,b,c,e))+7)//8
            rhs = signatures(c, e, True)
            for i,j,x,lm in signatures(a, b, False):
                if a == b and i > j:
                    continue
                for k,l,y,rm in rhs:
                    if x+y < need or (b == c and j > k) or (c == e and k > l):
                        continue
                    eligible += 1
                    if lm & rm:
                        cut += 1
                    else:
                        remaining.append((i,j,k,l))

payload = json.dumps([[Z[i] for i in ids] for ids in remaining],
                     separators=(",", ":")).encode()
digest = hashlib.sha256(payload).hexdigest()
print("profiles, eligible, universal cut, residual:", profiles, eligible, cut, len(remaining))
print("residual SHA256:", digest)
assert digest == "d93bf691098f13b7652874b8c7b2be1103555020a8e8707bb8c11e87185a44eb"
assert (profiles, eligible, cut, len(remaining)) == (270, 3517617, 3517127, 490)
# Portable checkpoint in stdout in case the labeled pass hits the time limit.
print("residual IDs (base85/zlib/little-endian uint16, four per shape):",
      base64.b85encode(zlib.compress(np.asarray(remaining, dtype="<u2").tobytes(), 9)).decode(),
      flush=True)
signatures.cache_clear()

maps = [tuple((u*b+v) % 7 for b in range(7)) for u in range(1,7) for v in range(7)]
assert len(set(maps)) == 42 and all(len(set(p)) == 7 for p in maps)

@cache
def labeled(i):
    labs = sorted(set(permutations(Z[i])))
    index = {x:j for j,x in enumerate(labs)}
    seen, reps, weights = set(), [], []
    for j,x in enumerate(labs):
        if j not in seen:
            orbit = {index[tuple(x[b] for b in p)] for p in maps}
            assert j in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            reps.append(j)
            weights.append(len(orbit))
    assert len(seen) == sum(weights) == len(labs)
    return labs, np.asarray(reps), np.asarray(weights, dtype=np.int64), row_dp(labs)

@lru_cache(maxsize=24)
def exact_half(i, j, anchor):
    _, reps, _, X = labeled(i)
    Y = labeled(j)[3]
    if anchor:
        X = X[reps]
    M = np.full((len(X), len(Y), 2, 8, 7), BAD, dtype=np.int16)
    for t in range(min(14, sum(Z[i]))+1):
        for u in range(t % 2, min(14-t, sum(Z[j]))+1, 2):
            dest = M[:, :, t % 2, (t+u)//2]
            for q in range(7):
                if np.any(X[:, t, q] >= 0):
                    v = X[:, t, q, None, None] + np.roll(Y[:, u], q, axis=1)[None, :, :]
                    np.maximum(dest, v, out=dest)
    M[M < 0] = BAD
    return M.reshape(-1, 2, 8, 7)

def unsplit(rows):
    cells = [(a,b,c) for a,z in enumerate(rows) for b,c in enumerate(z) if c]
    d = np.full((15, 4, 7), BAD, dtype=np.int16)
    d[0,0,0] = 0
    past = []
    for a,b,c in cells:
        past.append(d)
        old, d = d, d.copy()
        for k in range(1, c+1):
            prev = old[:-k][:, np.arange(4) ^ (a*(k % 2)), :]
            v = np.roll(prev, k*b, axis=2) + k*(c-k)
            np.maximum(d[k:], v, out=d[k:])
        d[d < 0] = BAD
    best = int(d[14,0,0])
    if best < 0:
        return -1, None
    t, g, q, score = 14, 0, 0, best
    choice = [[0]*7 for _ in rows]
    for (a,b,c), old in zip(reversed(cells), reversed(past)):
        for k in range(min(t,c)+1):
            gg, qq = g ^ (a*(k % 2)), (q-k*b) % 7
            prev = int(old[t-k,gg,qq])
            if prev >= 0 and prev + k*(c-k) == score:
                choice[a][b] = k
                t, g, q, score = t-k, gg, qq, prev
                break
        else:
            raise AssertionError("no predecessor")
    assert (t,g,q,score) == (0,0,0,0)
    return best, choice

minima = []
global_min = 100
evaluations = covered = failed = 0
for ids in remaining:
    sizes = [len(labeled(i)[0]) for i in ids]
    options = []
    for a,b in permutations(range(4), 2):
        c,e = sorted(set(range(4))-{a,b})
        l = len(labeled(ids[a])[1])*sizes[b]
        r = sizes[c]*sizes[e]
        options.append((l*r+30*(l+r), max(l,r), a,b,c,e))
    _,_,a,b,c,e = min(options)
    # Anchor only row a. A COMMON affine change preserves the target:
    # the 14-point quotient sum becomes u*q+14*v = u*q in F_7.
    L = exact_half(ids[a], ids[b], True).reshape(-1,112)
    R0 = exact_half(ids[c], ids[e], False)
    R = np.take(R0[:, :, ::-1, :], (-np.arange(7)) % 7, axis=3).reshape(-1,112)
    weights = np.repeat(labeled(ids[a])[2], sizes[b])
    assert len(weights) == len(L) and int(weights.sum())*len(R) == prod(sizes)
    covered += prod(sizes)
    evaluations += len(L)*len(R)
    local_min = 100
    step = max(1, 16384//len(R))
    for pos in range(0, len(L), step):
        best = (L[pos:pos+step, None, :] + R[None, :, :]).max(axis=2)
        best[best < 0] = -1
        failed += int((best < 6).sum(axis=1) @ weights[pos:pos+len(best)])
        m = int(best.min())
        local_min = min(local_min, m)
        if m < global_min:
            global_min = m
            il,ir = np.unravel_index(best.argmin(), best.shape)
            ia,ib = divmod(pos+int(il), sizes[b])
            ic,ie = divmod(int(ir), sizes[e])
            witness = [None]*4
            witness[a] = labeled(ids[a])[0][labeled(ids[a])[1][ia]]
            for h,j in ((b,ib),(c,ic),(e,ie)):
                witness[h] = labeled(ids[h])[0][j]
            check, counts = unsplit(witness)
            assert check == global_min
    minima.append(local_min)

assert covered == 431327645
print("anchor evaluations, labeled coverage, labeled failures:", evaluations, covered, failed)
print("histogram of minimum optimal slack per residual shape:", sorted(Counter(minima).items()))
print("least residual optimum:", global_min)
print("capacity rows attaining it:", witness)
print("optimal projected selection:", counts)
print("minima SHA256 (+1 byte encoding):", hashlib.sha256(bytes(x+1 for x in minima)).hexdigest())

bits = [tuple(i for i in range(7) if m >> i & 1) for m in range(128)]
for m,A in enumerate(bits):
    sums = [set() for _ in range(len(A)+1)]
    s = m
    while True:
        sums[len(bits[s])].add(sum(bits[s]) % 7)
        if not s:
            break
        s = (s-1) & m
    assert all(len(S) >= min(7, 1+k*(len(A)-k)) for k,S in enumerate(sums))
for A,B in product(bits[1:], repeat=2):
    assert len({(a+b) % 7 for a in A for b in B}) >= min(7, len(A)+len(B)-1)
print("verified lift bounds:", sum(len(A)+1 for A in bits), "cell cases;", 127**2, "sumset pairs")

d = np.zeros((15,14,14), dtype=np.int64)
d[0,0,0] = 1
for x,y in product(range(14), range(2)):
    for j in range(14,0,-1):
        d[j] += np.roll(d[j-1], (x,y), axis=(0,1))
assert int(d[14].sum()) == comb(28,14)
print("28-point C14 x {0,1}: D14(0) =", int(d[14,0,0]), "; all 14-subsets =", int(d[14].sum()))
```
