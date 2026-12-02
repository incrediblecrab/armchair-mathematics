```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from pathlib import Path
import numpy as np

cols = [
(3,2,4,40,1616,32,1088,2176,33587456,1536,1024,2048,69632,679936,540672,32768,65536,655360,1310720,524288,1048576,2097152,12582912,8388608,16809984,33554432),
(1,3,4,8,16,40,80,128,256,528,1616,2176,4096,8192,24576,33587456,69632,139264,262144,679936,1310720,2097152,4194304,12582912,16777472,33554432),
(1,26,20,8,16,416,320,128,256,512,16790528,10240,4096,8192,16384,425984,327680,131072,262144,6815744,5242880,2097152,4194304,8388608,16777216,33562624),
(1,2,4,10,22,32,64,160,352,512,1024,2048,5120,16788480,16384,32768,65536,163840,360448,524288,1048576,2621440,5767168,8388608,16777216,33555456),
(1,22,28,24,16,352,448,384,256,512,16788480,16791552,12288,8192,16384,360448,458752,393216,262144,5767168,7340032,6291456,4194304,8388608,16777216,33558528)]
def apply(a,x):
    y = 0
    while x:
        b = x & -x
        y ^= a[b.bit_length()-1]; x ^= b
    return y
p = [1<<23]; ix = {p[0]:0}
for x in p:
    for a in cols:
        y = apply(a,x)
        if y not in ix:
            ix[y] = len(p); p.append(y)
n = len(p); one = np.arange(n,dtype=np.uint16)
R = np.array([[ix[apply(a,x)] for x in p] for a in cols],dtype=one.dtype)
def inv(a):
    b = np.empty_like(a); b[a] = one
    return b
def pw(x,k):
    a = one
    while k:
        if k&1: a = x[a]
        x = x[x]; k >>= 1
    return a
rng = np.random.default_rng(224)
def word():
    a = one
    for j in rng.integers(5,size=22): a = R[j][a]
    return a
G = []
for _ in range(8):
    a,b = word(),word()
    G.append(inv(a)[inv(b)[a[b]]])
T = np.empty((n,n),dtype=one.dtype); T[0] = one
q = [0]; seen = {0}
for x in q:
    for a in G:
        y = int(a[x])
        if y not in seen:
            seen.add(y); q.append(y); T[y] = a[T[x]]
assert len(q)==n==1755
Ti = np.argsort(T,axis=1).astype(one.dtype)
hs = []; el = [one]; seen = {one.tobytes()}
for _ in range(400):
    x = int(rng.integers(n)); a = G[int(rng.integers(len(G)))]
    h = Ti[a[x]][a[T[x]]]
    if h.tobytes() not in seen:
        hs.append(h); el = [one]; seen = {one.tobytes()}
        for h in el:
            for a in hs:
                v = a[h]; k = v.tobytes()
                if k not in seen: seen.add(k); el.append(v)
        if len(el)==10240: break
assert len(el)==10240
P = np.array(el); size = n*len(P)
del el, seen
B = np.array([0,102,11])
lookup = np.full((n,n),-1,dtype=np.int16)
lookup[P[:,B[1]],P[:,B[2]]] = np.arange(len(P))
assert np.count_nonzero(lookup>=0)==len(P)
def key(a): return a[B].tobytes()
def decode(triple):
    i,b,c = triple
    j = int(lookup[Ti[i,b],Ti[i,c]])
    return None if j<0 else T[i][P[j]]
def inside(a):
    t = decode(a[B])
    return t is not None and np.array_equal(a,t)
outer = next(a for a in R if not inside(a))
def closure(gs,limit):
    el = [one]; keys = {key(one)}
    for h in el:
        for a in gs:
            v = a[h]; k = key(v)
            if k not in keys:
                if len(el)==limit: return None
                keys.add(k); el.append(v)
    return np.array(el)
def transport(x,y,first=False):
    hx = P[:,x[0]]
    perm = np.argsort(hx)
    edges = np.searchsorted(hx[perm],np.arange(n+1))
    d = Ti[one,y].astype(np.intp); ss = edges[d]; ll = edges[d+1]-ss
    out = []
    for ids in np.array_split(np.flatnonzero(ll),max(1,(int(ll.sum())+119999)//120000)):
        l = ll[ids]; ii = np.repeat(ids,l)
        jj = perm[np.arange(len(ii))+np.repeat(ss[ids]+l-np.cumsum(l),l)]
        for b in B[1:]:
            good = T[ii,P[jj,x[b]]] == y[T[ii,P[jj,b]]]
            ii,jj = ii[good],jj[good]
        if first and len(ii): return True
        out.extend(T[i][P[j]] for i,j in zip(ii,jj))
    return False if first else out

triples = [(0,102,11),(0,1724,68),(0,1539,41),(0,310,11),(115,58,1347),
           (145,1734,98),(1246,1016,1116),(225,1664,1571),(1319,740,220),
           (0,470,77),(872,388,58),(1700,1301,498),(531,1378,273),
           (94,465,1180),(1005,475,43),(0,1300,77)]
reps = list(map(decode,triples))
m = [1,10,5,2,4,8,4,2,13,4,16,8,12,6,3,8]
N = [size,40,200,10240,256,64,128,1536,78,384,32,64,24,24,216,64]
weights = [size//a*sum(gcd(i,b)==1 for i in range(1,b+1)) for a,b in zip(N,m)]
assert sum(weights)==size

# A Singer cycle and an involution generate PSL3(3); discard candidates
# with a mixed word whose order cannot occur in PSL3(3).
c = reps[8]; A = None
cps = [pw(c,i) for i in range(1,7)]
rng = np.random.default_rng(22406)
for attempt in range(6000):
    t = T[int(rng.integers(n))][P[int(rng.integers(len(P)))]]
    z = t[reps[(3,7)[attempt%2]]][inv(t)]
    if not all(any(key(pw(v[z],e))==key(one) for e in (8,6,13)) for v in cps):
        continue
    A = closure([c,z],5616)
    if A is not None and len(A)==5616: break
else:
    raise AssertionError("no Singer-cycle extension found")
a_keys = set(map(key,A))
d = next(t for t in transport(c,inv(c)) if key(t) not in a_keys
         and key(t[z][inv(t)]) in a_keys)
K = closure([c,z,d],11232)
assert K is not None and len(K)==11232
print("L3(3):2 generators, images of base:",[a[B].tolist() for a in (c,z,d)],flush=True)

def signature(x):
    v = x.tolist(); visited = bytearray(n); cnt = Counter()
    for i in range(n):
        if not visited[i]:
            j = i; k = 0
            while not visited[j]:
                visited[j] = 1; j = v[j]; k += 1
            cnt[k] += 1
    return tuple(sorted(cnt.items()))
by = defaultdict(list)
for i,r in enumerate(reps): by[signature(r)].append(i)
def fuse(h):
    js = by[signature(h)]
    if len(js)>1:
        js = [j for j in js if any(transport(pw(reps[j],u),h,True)
              for u in range(1,m[j]+1) if gcd(u,m[j])==1)]
    assert len(js)==1
    return js[0]
outermap = [fuse(outer[r][inv(outer)]) for r in reps]
assert sorted(outermap)==list(range(16))
print("outer automorphism on cyclic rows:",outermap)
counts = Counter(); done = set()
ki = np.arange(len(K))[:,None]
kb = np.column_stack([(K==b).argmax(axis=1) for b in B])
for h in K:
    if key(h) in done: continue
    cl = {a.tobytes() for a in K[ki,h[kb]]}
    assert not cl.intersection(done)
    done.update(cl)
    counts[fuse(h)] += len(cl)
assert len(done)==sum(counts.values())==len(K)
marks = [Fraction(size*counts[j],len(K)*w) for j,w in enumerate(weights)]
assert all(f.denominator==1 for f in marks)
marks = list(map(int,marks))
marks2 = [marks[outermap.index(j)] for j in range(16)]
for label,fs in [("L3(3):2",marks),("outer image",marks2)]:
    zrows = [i for i,f in enumerate(fs) if not f]
    D = sum(weights[i] for i in zrows)
    assert sum(w*f for w,f in zip(weights,fs))==size
    print(label,"marks",fs,"zero rows",zrows,"D",D,"delta",Fraction(D,size),
          "325D-89|G|",325*D-89*size,flush=True)
for path in ("/usr/share/gap/pkg","/usr/local/share/gap/pkg","/usr/share/sagemath",
             "/opt/gap/pkg"):
    if Path(path).is_dir():
        print("Installed mathematical data:",path,
              [p.name for p in Path(path).iterdir() if p.name.lower().startswith(("tom","ctbl","atlas"))])
```
