```python
from itertools import product, combinations_with_replacement
from collections import Counter
import random
import numpy as np

q = 9
h = q // 3
K, T = 5*q, 10*q-5
rng = random.Random(261021577)
residues = sorted(product(range(3), repeat=5), key=lambda s: sum(x != 0 for x in s))

def witness(a, b, c):
    for s in residues:
        if any(x > z for x, z in zip(s, c)):
            continue
        layers = [{0: None}]
        for i in range(5):
            t = h*(s[i-1]-s[i-2])
            hi = a[i]+c[i]-(c[i]-s[i]) % 3
            opts = []
            for n in range(s[i], hi+1):
                v = (n+t) % q
                if v <= b[i]:
                    z = s[i]+3*((min(n, c[i])-s[i])//3)
                    opts.append((n+v, (n-z, v, z)))
            nxt = {}
            for old in layers[-1]:
                for length, counts in opts:
                    if old+length <= K:
                        nxt[old+length] = (old, counts)
            if not nxt:
                break
            layers.append(nxt)
        if len(layers) == 6 and K in layers[-1]:
            j, use = K, []
            for layer in layers[:0:-1]:
                j, x = layer[j]
                use.append(x)
            use.reverse()
            x, y, z = zip(*use)
            coord = tuple(x[i]+z[i]-y[i]+h*(z[i-1]-z[i-2]) for i in range(5))
            assert all(0 <= u <= m for row, cap in zip((x,y,z),(a,b,c)) for u,m in zip(row,cap))
            assert sum(map(sum,use)) == K and all(v % q == 0 for v in coord)
            return sum(v != 0 for v in s), use, coord
    return None

def check(a, b, c):
    assert sum(a)+sum(b)+sum(c) == T
    w = witness(a, b, c)
    if w is None:
        print("ZERO CANDIDATE", q, "a,b,c =", a,b,c, flush=True)
        raise SystemExit
    return w

hist = Counter()
for c in product(range(6), repeat=5):
    if sum(c) == 5:
        w = check((8,)*5, (8,)*5, c)
        hist[w[0]] += 1
print("Intact opposite bases plus five perturbations: minimum nonzero residue support histogram", dict(hist))
print("Example a=b=(8,)*5, c=(5,0,0,0,0):", check((8,)*5,(8,)*5,(5,0,0,0,0)), flush=True)

# Exhaust the permutation-invariant first filter s=(0,0,0,0,0).
# P=a+c-(c mod 3). Every P in [2,14] admits each remainder 0,1,2.
# For this filter only, local attainable lengths depend just on (P,b).
types = list(product(range(2,15), range(9)))
lens = [tuple(n+n%q for n in range(p+1) if n%q <= b) for p,b in types]
mask = (1 << (K+1))-1
def extend(bits, choices):
    out = 0
    for v in choices:
        out |= bits << v
    return out & mask

one = [extend(1,L) for L in lens]
pairs = list(combinations_with_replacement(range(len(types)),2))
two = {(i,j): extend(one[i],lens[j]) for i,j in pairs}
def reverse(bits):
    return int(format(bits, f"0{K+1}b")[::-1],2)
rev = np.array([reverse(two[p]) for p in pairs], dtype=np.uint64)
weight = [sum(t) for t in types]
pw = np.array([weight[i]+weight[j] for i,j in pairs], dtype=np.int16)
start = {i:pairs.index((i,i)) for i in range(len(types))}
tot, failed = 0, 0
by_weight = np.zeros(T+1, dtype=np.int64)
sample = []
for k in range(len(types)):
    u = start[k]
    wr, rr = pw[u:], rev[u:]
    for i,j in combinations_with_replacement(range(k+1),2):
        wt = weight[i]+weight[j]+weight[k]
        ok = (wr >= T-10-wt) & (wr <= T-wt)
        tot += int(np.count_nonzero(ok))
        bits = extend(two[i,j], lens[k])
        if bits & (1 << K):
            continue
        idx = np.flatnonzero(ok & ((rr & np.uint64(bits)) == 0))
        m = len(idx)
        if not m:
            continue
        by_weight += np.bincount(wt+wr[idx], minlength=T+1)
        # Uniform reservoir of up to 256 surviving profile multisets.
        old = failed
        failed += m
        if failed <= 256:
            sample.extend((i,j,k,*pairs[u+int(v)]) for v in idx)
        else:
            keep_new = int(rng.hypergeometric(m, old, 256)) if hasattr(rng, "hypergeometric") else sum(v >= old for v in rng.sample(range(failed),256))
            sample = rng.sample(sample,256-keep_new)
            sample.extend((i,j,k,*pairs[u+int(idx[v])]) for v in rng.sample(range(m),keep_new))

print("All realizable sorted (P,b) profile multisets:", tot)
print("Surviving s=0 filter:",failed,"by sum(P+b):", {i:int(n) for i,n in enumerate(by_weight) if n},flush=True)
rs = {n:[r for r in residues if sum(r)==n] for n in range(11)}
hist = Counter()
hard = None
for profile in sample:
    for _ in range(4):
        order = list(profile)
        rng.shuffle(order)
        P,b = zip(*(types[i] for i in order))
        r = rng.choice(rs[T-sum(P)-sum(b)])
        # Least c for each (P,b,r) is the hardest: larger c differing by
        # multiples of 3 preserves all upper endpoints and enables more residues.
        c = tuple(v+3*max(0,(p-8+2)//3) for p,v in zip(P,r))
        a = tuple(p+v-z for p,v,z in zip(P,r,c))
        w = check(a,b,c)
        hist[w[0]] += 1
        if hard is None or w[0] > hard[0]:
            hard = (w[0],a,b,c,w[1],w[2])
print("Random cyclic orders/remainders of surviving profiles: minimum support histogram",dict(hist))
print("Largest minimum support example (support,a,b,c, selected (ordinary,negative,perturbed) by coordinate, integer sum):",hard)
```
