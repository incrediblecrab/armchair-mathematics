```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations, product
import numpy as np

# Exhaust the same interval-composition hypothesis up to 24 blocks,
# the maximum length of the requested undoubled interleavings.
N, P = 24, 998244353
A, B = 0x9E3779B185EBCA87, 0xC2B2AE3D27D4EB4E
mask64 = (1 << 64) - 1
flip = str.maketrans("01", "10")

def canon(w):
    return min(w, w[::-1])

def pair(u, v):
    return tuple(sorted((canon(u), canon(v))))

@cache
def signature(w):
    a = [0, *accumulate(map(int, w))]
    return tuple(tuple(sorted(a[i+k]-a[i] for i in range(len(a)-k)))
                 for k in range(1, len(a)))

@cache
def halves(n):
    rows = defaultdict(list)
    for code in range(1 << n):
        w = format(code, f"0{n}b")
        mon, pre, suf, H = 1, 0, 0, 0
        for c in w:
            x = A if c == "0" else B
            mon = mon*x & mask64
            pre = (pre+mon) & mask64
            suf = (1+suf)*x & mask64
            H = (H+suf) & mask64
        rows[w.count("1")].append((code, int(w[::-1],2), pre, suf, H))
    return {k: (np.array([r[0] for r in v],dtype=np.uint32),
                np.array([r[1] for r in v],dtype=np.uint32),
                *[np.array([r[i] for r in v],dtype=np.uint64) for i in (2,3,4)])
            for k,v in rows.items()}

def interval_twins(n):
    a, b = n//2, n-n//2
    left, right = halves(a), halves(b)
    pairs, examined = set(), 0
    for weight in range(n//2+1):
        ids, hashes = [], []
        for i in range(max(0,weight-b), min(a,weight)+1):
            u, ru, _, su, hu = left[i]
            v, rv, pv, _, hv = right[weight-i]
            code = (u[:,None] << b) | v
            keep = code <= ((rv << a) | ru[:,None])
            # H sums A^zeros B^ones over all nonempty intervals.
            # Cross-boundary intervals are suffix(u) times prefix(v).
            H = hu[:,None] + hv + su[:,None]*pv
            ids.append(code[keep])
            hashes.append(H[keep])
        ids, hashes = np.concatenate(ids), np.concatenate(hashes)
        examined += len(ids)*(1 if 2*weight == n else 2)
        ix = np.argsort(hashes)
        h = hashes[ix]
        eq = h[1:] == h[:-1]
        hit = np.zeros(len(h),dtype=bool)
        hit[1:] |= eq
        hit[:-1] |= eq
        buckets = defaultdict(list)
        for key, code in zip(h[hit], ids[ix[hit]]):
            buckets[int(key)].append(format(int(code), f"0{n}b"))
        for bucket in buckets.values():
            exact = defaultdict(list)
            for w in bucket:
                exact[signature(w)].append(w)
            for group in exact.values():
                for u,v in combinations(group,2):
                    pairs.add(pair(u,v))
                    if 2*weight < n:
                        pairs.add(pair(u.translate(flip),v.translate(flip)))
    assert examined == ((1 << n) + (1 << ((n+1)//2)))//2
    if n <= 10:
        brute = defaultdict(list)
        for code in range(1 << n):
            w = format(code,f"0{n}b")
            if w == canon(w):
                brute[signature(w)].append(w)
        assert pairs == {pair(u,v) for g in brute.values() for u,v in combinations(g,2)}
    return examined, pairs

def nonpal(n):
    return [w for k in range(1 << n) if (w := format(k,f"0{n}b")) != w[::-1]]

def interleave(s,t):
    return s + "".join(c+s for c in t)

specified, twofactor = set(), set()
for i in range(2,N):
    for j in range(2,N):
        if (i+1)*(j+1)-1 <= N:
            for s,t in product(nonpal(i),nonpal(j)):
                uv = pair(interleave(s,t),interleave(s,t[::-1]))
                if uv[0] != uv[1]:
                    twofactor.add(uv)
                    if max(i,j) <= 4:
                        specified.add(uv)

def make_moments(q):
    L = [0]+[pow(1-pow(q,j,P),-1,P) for j in range(1,3*N+1)]
    g = L[1]
    blocks = ((g*g,-2*g,1),(g*g-L[2],-g,1))
    rows, prev = [None], [[1]]
    for k in range(1,N+1):
        cur, row = [], []
        for b in range(k+1):
            t = int(b>0)
            h = prev[b-t]
            poly = [0]*(len(h)+2)
            for d,c in enumerate(blocks[t]):
                for i,x in enumerate(h):
                    poly[i+d] += c*x
            poly = [x % P for x in poly]
            val = sum(x*L[k+i] for i,x in enumerate(poly))
            row.append((val if k%2 else -val) % P)
            cur.append(poly)
        rows.append(row)
        prev = cur
    return rows

points = (3,243)
mom = {q:make_moments(q) for q in points}

@cache
def specialization(w,q,marked=False):
    a = [0,*accumulate(map(int,w))]
    rows, f = mom[q], [[1]]
    for j in range(1,len(a)):
        out = [0]*((j//2+1) if marked else 1)
        for i in range(j):
            k = j-i
            z = rows[k][a[j]-a[i]]
            shift = int(marked and k>1)
            for d,x in enumerate(f[i]):
                out[d+shift] += x*z
        f.append([x % P for x in out])
    return tuple(f[-1])

total = 1  # one reversal class at length zero; not counted below
total = 2  # both one-letter words have unique signatures
allpairs = set()
for n in range(2,N+1):
    count, pairs = interval_twins(n)
    total += count
    allpairs.update(pairs)
    if pairs:
        print("blocks, reversal classes, interval-twin pairs, not two-factor:",
              n,count,len(pairs),len(pairs-twofactor),flush=True)

assert specified <= twofactor <= allpairs
print("total reversal classes:",total,"interval-twin pairs:",len(allpairs),
      "specified:",len(specified),"all two-factor:",len(twofactor),
      "outside two-factor:",len(allpairs-twofactor))
run_hist, examples = Counter(), {}
delta, ties, survivors = [1,1],[0,0],[]
for u,v in sorted(allpairs):
    x,y = (specialization(w,3,True) for w in (u,v))
    r = next((i for i,(l,h) in enumerate(zip(x,y)) if l!=h),None)
    assert r not in (0,1)
    run_hist[r] += 1
    examples.setdefault(r,(u,v))
    diffs = []
    for i,q in enumerate(points):
        l,h = (specialization(w,q)[0] for w in (u,v))
        if q == 3:
            assert (sum(x)-l)%P == (sum(y)-h)%P == 0
        diff = (l-h)%P
        diffs.append(diff)
        delta[i] = delta[i]*diff**2 % P
        ties[i] += (diff == 0)
    if not any(diffs):
        survivors.append((u,v))
print("first differing run layer:",dict(run_hist),"examples:",examples)
print("full ties at q=3,243:",ties,"squared-difference products:",delta,
      "double survivors:",survivors)
if allpairs-twofactor:
    u,v = min(allpairs-twofactor,key=lambda uv:(len(uv[0]),uv))
    print("shortest non-two-factor pair:",u,v,
          "residues:",[tuple(specialization(w,q)[0] for q in points) for w in (u,v)])
```
