```python
from functools import cache
from collections import Counter
import hashlib
import tempfile
from pathlib import Path
import numpy as np

n = 12
target = 4863
out = Path(tempfile.mkdtemp(prefix="kalai12-orient-"))
chords = [(a,b) for a in range(n) for b in range(a+1,n) if 1 < b-a < n-1]
bit = {e: 1 << i for i,e in enumerate(chords)}
ear = bit[0,2]

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | bit.get((a,k),0) | bit.get((k,b),0)
                 for k in range(a+1,b) for x in triang(a,k) for y in triang(k,b))

T = sorted(triang(0,11))
assert len(T) == len(set(T)) == 16796 and all(t.bit_count() == 9 for t in T)
assert sum(bool(t & ear) for t in T) == target-1

def perm(s,h):
    return [bit[tuple(sorted(((s*a+h)%n,(s*b+h)%n)))] for a,b in chords]

def transform(t,p):
    z = 0
    while t:
        b = t & -t
        z |= p[b.bit_length()-1]
        t ^= b
    return z

rot, ref = perm(1,1), perm(-1,0)
loc, orbits = {}, []
for t in T:
    if t in loc:
        continue
    o = []
    x = t
    while x not in loc:
        loc[x] = len(orbits), len(o)
        o.append(x)
        x = transform(x,rot)
    assert x == t and len(o) in (1,2,3,4,6,12)
    orbits.append(o)
m = len(orbits)
assert len(loc) == len(T)
O = np.zeros((m,16), dtype=np.uint64)
for j,o in enumerate(orbits):
    O[j,:len(o)] = o
sizes = np.array(list(map(len,orbits)), dtype=np.int16)
q = np.array([sum(bool(x & ear) for x in o) for o in orbits], dtype=np.int16)
mirror = np.array([loc[transform(o[0],ref)] for o in orbits], dtype=np.int16)
assert q.sum() == 4862 and all(mirror[mirror[j,0],0] == j for j in range(m))

@cache
def alpha_table(d,profile):
    full = (1 << d)-1
    adj = [((profile << i) | (profile >> (d-i))) & full for i in range(d)]
    A = bytearray(1 << d)
    for u in range(1,1 << d):
        b = u & -u
        v = u ^ b
        A[u] = max(A[v], 1 + A[v & adj[b.bit_length()-1]])
    return bytes(A)

keys, types, keyid = [], [], {}
for o in orbits:
    k = (len(o),sum(1 << i for i,x in enumerate(o) if x & o[0]))
    if k not in keyid:
        keyid[k] = len(keys)
        keys.append(k)
    types.append(keyid[k])
A = np.zeros((len(keys),4096), dtype=np.uint8)
for i,k in enumerate(keys):
    a = np.frombuffer(alpha_table(*k), dtype=np.uint8)
    A[i,:len(a)] = a
types = np.array(types, dtype=np.intp)
uncut = A[types,(1 << sizes.astype(np.int32))-1]
assert np.all(uncut >= q)

offset = np.r_[0,np.cumsum(sizes, dtype=np.int32)]
N = np.lib.format.open_memmap(out/"meet.npy", mode="w+", dtype=np.uint16,
                              shape=(len(T),m))
for j,o in enumerate(orbits):
    for i,x in enumerate(o):
        packed = np.packbits((O & np.uint64(x)) != 0, axis=1, bitorder="little")
        N[offset[j]+i] = packed.view("<u2").ravel()
    assert N[offset[j],j] == keys[types[j]][1]
N.flush()

@cache
def orientation_reps(d,allow_reflection):
    rem = set(range(1 << d))
    reps = []
    full = (1 << d)-1
    for u in range(1 << d):
        if u not in rem:
            continue
        reps.append(u)
        rev = sum(1 << ((-i)%d) for i in range(d) if u >> i & 1)
        for v in ((u,rev) if allow_reflection else (u,)):
            for h in range(d):
                rem.discard(((v << h) | (v >> (d-h))) & full)
    assert not rem
    return reps

records = []
stats = Counter()
for j,o in enumerate(orbits):
    h = int(mirror[j,0])
    if j > h:
        continue
    k = int(q[j])+1
    d = len(o)
    for u in orientation_reps(d,j==h):
        if u.bit_count() != k or A[types[j],u] != k:
            continue
        idx = [i for i in range(d) if u >> i & 1]
        L = np.bitwise_and.reduce(N[offset[j]+np.array(idx)], axis=0)
        bound = int(A[types,L].sum(dtype=np.int64))
        records.append((j,u,bound))
        stats[k,bound >= target] += 1
rows = np.array(records, dtype=np.int32).reshape(-1,3)
live = sorted((r for r in records if r[2] >= target),key=lambda r:(r[0],r[1]))
np.savez(out/"scan.npz", O=O, sizes=sizes, q=q, mirror=mirror, offset=offset,
         types=types, A=A, rows=rows)
with (out/"survivors.tsv").open("w") as f:
    for j,u,b in live:
        print(hex(orbits[j][0]), len(orbits[j]), hex(u), b, sep="\t",file=f)
print("checkpoint",out)
print("rotation_orbits",m,"dihedral_shapes",sum(j<=mirror[j,0] for j in range(m)),
      "unconditioned_orbit_bound",int(uncut.sum()))
print("by seed size (all reps, surviving reps):",
      {k:(stats[k,False]+stats[k,True],stats[k,True]) for k,_ in sorted(stats)})
print("seeds",len(records),"survivors",len(live),"surviving shapes",len({j for j,u,b in live}),
      "root bound range",(min(b for j,u,b in records),max(b for j,u,b in records)))
print("survivor manifest SHA256",hashlib.sha256((out/"survivors.tsv").read_bytes()).hexdigest())
print("largest surviving bounds: (base mask, clockwise rotation offsets, bound)")
for j,u,b in sorted(live,key=lambda r:(-r[2],r[0],r[1]))[:20]:
    print(hex(orbits[j][0]),[i for i in range(len(orbits[j])) if u>>i&1],b)
print("fan seeds: (offsets, number meeting seed, orbit bound)")
j,_ = loc[sum(bit[a,b] for a,b in chords if a==0)]
for jj,u,b in records:
    if jj == j:
        idx = [i for i in range(12) if u>>i&1]
        L = np.bitwise_and.reduce(N[offset[j]+np.array(idx)],axis=0)
        count = sum(int(v).bit_count() for v in L)
        assert count == 6071
        print(idx,count,b)
```
