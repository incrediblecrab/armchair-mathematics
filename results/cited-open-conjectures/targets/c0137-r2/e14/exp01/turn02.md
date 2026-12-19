```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from ctypes.util import find_library
from shutil import which
import pickle
import time
import numpy as np

start = time.monotonic()
work = Path("/home/runner/work/_temp/w/nicol-octic-k65pmmv8")
with (work/"pairs.pkl").open("rb") as f:
    rows, polys, cycl = pickle.load(f)

print("native libraries:", {k:find_library(k) for k in ("flint","ntl","pari","gmp")})
print("executables:", {k:which(k) for k in ("g++","gp","Singular","sage")}, flush=True)

def bits(v):
    return int.from_bytes(np.packbits(np.array(v, dtype=np.int64).astype(np.uint8) & 1,
                                      bitorder="little").tobytes(), "little")

def mul2(a,b):
    if a.bit_count() < b.bit_count():
        a,b = b,a
    z = 0
    while b:
        t = b & -b
        z ^= a << (t.bit_length()-1)
        b ^= t
    return z

def div2(a,b):
    if b == 1:
        return a,0
    d = b.bit_length()
    q = 0
    while a.bit_length() >= d:
        k = a.bit_length()-d
        q |= 1 << k
        a ^= b << k
    return q,a

P = {j:bits(v) for j,v in polys.items()}
D = max(a.bit_length() for a in P.values())
gens = tuple(257+2*i for i in range(128))  # every monic octic with F(0)=1 mod 2
masks = []
for g in gens:
    r = 1
    powers = bytearray(D)
    for k in range(D):
        powers[k] = r
        r = (r << 1) ^ (g if r & 128 else 0)
    a = np.frombuffer(powers, dtype=np.uint8)
    masks.append(tuple(int.from_bytes(np.packbits((a >> b) & 1, bitorder="little").tobytes(),
                                       "little") for b in range(8)))

@cache
def residues(q):
    return bytes(sum(((q & s).bit_count() & 1) << b for b,s in enumerate(ms)) for ms in masks)

byC = defaultdict(list)
low = 0
for i,(n,m,kind,exc,van,C) in enumerate(rows):
    if max(len(polys[n]),len(polys[m]))-1-sum(len(cycl[k])-1 for k in C) <= 8:
        low += 1
    else:
        byC[C].append(i)

survive = []
hist = Counter()
bykind = Counter()
cyclbits = {k:bits(v) for k,v in cycl.items()}
for C,ids in byC.items():
    c = 1
    for k in C:
        c = mul2(c,cyclbits[k])
    js = sorted({j for i in ids for j in rows[i][:2]})
    idx = {j:i for i,j in enumerate(js)}
    qr = [div2(P[j],c) for j in js]
    # Polynomial quotient on division by a fixed monic C is linear.
    # Since C divides the sum in Z[x], these quotients add to (S/C) mod 2.
    V = np.frombuffer(b"".join(residues(q) for q,r in qr),dtype=np.uint8).reshape(-1,128)
    for t in range(0,len(ids),2048):
        batch = ids[t:t+2048]
        u = [idx[rows[i][0]] for i in batch]
        v = [idx[rows[i][1]] for i in batch]
        assert all(qr[a][1] == qr[b][1] for a,b in zip(u,v))
        hits = np.packbits(V[u] == V[v], axis=1, bitorder="little")
        for i,h in zip(batch,hits):
            mask = int.from_bytes(h.tobytes(),"little")
            hist[mask.bit_count()] += 1
            if mask:
                survive.append((i,mask))
                bykind[rows[i][2],bool(rows[i][4])] += 1

survive.sort()
assert low + sum(hist.values()) == len(rows)
with (work/"mod2.pkl").open("xb") as f:
    pickle.dump(survive,f,protocol=5)
print("residual degree <=8:", low, "sieved:", sum(hist.values()),
      "excluded mod 2:", hist[0], "surviving pairs:", len(survive))
print("surviving (pair, modular octic) incidences:", sum(k*v for k,v in hist.items()))
print("surviving pairs by (extra set, vanishing node):", sorted(bykind.items()))
print("divisor-count distribution:", sorted(hist.items()))
print("distinct quotient polynomials mod 2:", residues.cache_info().currsize,
      "elapsed seconds:", round(time.monotonic()-start,2))
```
