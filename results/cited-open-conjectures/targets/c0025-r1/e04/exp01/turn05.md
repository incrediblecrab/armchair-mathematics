```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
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
        if k&1:
            a = x[a]
        x = x[x]; k >>= 1
    return a
def signature(x):
    v = x.tolist(); visited = bytearray(n); c = Counter()
    for i in range(n):
        if not visited[i]:
            j = i; k = 0
            while not visited[j]:
                visited[j] = 1; j = v[j]; k += 1
            c[k] += 1
    return tuple(sorted(c.items()))
rng = np.random.default_rng(224)
def word():
    a = one
    for j in rng.integers(5,size=22):
        a = R[j][a]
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
                if k not in seen:
                    seen.add(k); el.append(v)
        if len(el)==10240:
            break
assert len(el)==10240
H = np.array(el); size = n*len(H)
del el, seen
B = np.array([0,102,11])
lookup = np.full((n,n),-1,dtype=np.int16)
lookup[H[:,B[1]],H[:,B[2]]] = np.arange(len(H))
assert np.count_nonzero(lookup>=0)==len(H)
def key(a):
    return a[B].tobytes()
def decode(triple):
    i,b,c = triple
    j = int(lookup[Ti[i,b],Ti[i,c]])
    assert j>=0
    return T[i][H[j]]
def closure(gs,limit):
    el = [one]; keys = {key(one)}
    for h in el:
        for a in gs:
            v = a[h]; k = key(v)
            if k not in keys:
                if len(el)==limit:
                    return None
                keys.add(k); el.append(v)
    return np.array(el)
def transport(x,y,first=False):
    hx = H[:,x[0]]
    perm = np.argsort(hx)
    edges = np.searchsorted(hx[perm],np.arange(n+1))
    d = Ti[one,y].astype(np.intp); ss = edges[d]; ll = edges[d+1]-ss
    out = []
    for ids in np.array_split(np.flatnonzero(ll),max(1,(int(ll.sum())+119999)//120000)):
        l = ll[ids]; ii = np.repeat(ids,l)
        jj = perm[np.arange(len(ii))+np.repeat(ss[ids]+l-np.cumsum(l),l)]
        for b in B[1:]:
            good = T[ii,H[jj,x[b]]] == y[T[ii,H[jj,b]]]
            ii,jj = ii[good],jj[good]
        if first and len(ii):
            return True
        out.extend(T[i][H[j]] for i,j in zip(ii,jj))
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
by = defaultdict(list)
for i,r in enumerate(reps):
    sig = signature(r)
    assert lcm(*(k for k,_ in sig))==m[i]
    by[sig].append(i)
def report(label,K):
    keys = set(); counts = Counter(); ki = np.arange(len(K))[:,None]
    kb = np.column_stack([(K==b).argmax(axis=1) for b in B])
    for h in K:
        if key(h) in keys:
            continue
        cl = {a.tobytes() for a in K[ki,h[kb]]}
        assert not keys.intersection(cl)
        keys.update(cl)
        js = by[signature(h)]
        if len(js)>1:
            js = [j for j in js if any(transport(pw(reps[j],u),h,True)
                      for u in range(1,m[j]) if gcd(u,m[j])==1)]
        assert len(js)==1
        counts[js[0]] += len(cl)
    assert len(keys)==sum(counts.values())==len(K)
    marks = [Fraction(size*counts[j],len(K)*w) for j,w in enumerate(weights)]
    assert all(f.denominator==1 for f in marks)
    z = [j for j,f in enumerate(marks) if f==0]
    D = sum(weights[j] for j in z)
    print(label,"degree",size//len(K),"marks",list(map(int,marks)),"zero rows",z,
          "D",D,"delta",Fraction(D,size),"325D-89|G|",325*D-89*size,flush=True)

# Construct A6 from an icosahedral A5 and an element normalizing its A4.
x = reps[14]
norm3 = transport(x,x)+transport(x,inv(x))
assert len(norm3)==216
eye = key(one)
rng = np.random.default_rng(22405)
A6 = None; a5tries = 0
for attempt in range(12000):
    t = T[int(rng.integers(n))][H[int(rng.integers(len(H)))]]
    z = t[reps[[3,7][attempt%2]]][inv(t)]
    if key(pw(x[z],5))!=eye:
        continue
    A5 = closure([x,z],60)
    assert A5 is not None and len(A5)==60
    a5tries += 1
    b = next(b for b in A5 if key(b)!=eye and key(b[b])==eye and key(pw(x[b],3))==eye)
    A4 = closure([x,b],12)
    assert A4 is not None and len(A4)==12
    a4 = set(map(key,A4)); a5 = set(map(key,A5))
    for t in norm3:
        if key(t) in a5 or key(t[b][inv(t)]) not in a4:
            continue
        K = closure([x,z,t],360)
        if K is not None and len(K)==360:
            A6 = K; g6 = [x,z,t]
            break
    if A6 is not None:
        break
print("A5s tried",a5tries,"A6 constructed",A6 is not None,flush=True)
if A6 is not None:
    a6 = set(map(key,A6))
    v = x[z]
    norm5 = [t for e in range(1,5) for t in transport(v,pw(v,e))]
    assert len(norm5)==200
    # Frattini argument: A6 times the normalizers preserving its Sylow C5.
    good = [t for t in norm5 if all(key(t[a][inv(t)]) in a6 for a in g6)]
    expected = len(A6)*len(good)//sum(key(t) in a6 for t in good)
    gens = g6[:]; K = A6; keys = a6
    for t in good:
        if key(t) not in keys:
            gens.append(t); K = closure(gens,expected)
            assert K is not None
            keys = set(map(key,K))
    assert len(K)==expected
    print("order 360 subgroup gens", [a[B].tolist() for a in g6],
          "normalizer gens",[a[B].tolist() for a in gens],flush=True)
    report("N_G(A6)",K)

# Construct PSL2(25) using its split BN-pair. Find the Borel's E25,
# a split torus C12 in its normalizer, and the Weyl element inverting C12.
v = reps[2]
cv = {key(pw(v,e)) for e in range(5)}
y = next(a for a in transport(v,v) if key(a) not in cv and key(pw(a,5))==eye)
E = closure([v,y],25); assert E is not None and len(E)==25
ekeys = set(map(key,E))
NG = [t for a in E[1:] for t in transport(v,a) if key(t[y][inv(t)]) in ekeys]
assert len(NG)==1200
done = set(); hits = 0
for c in NG:
    if key(c) in done or key(pw(c,12))!=eye or key(pw(c,6))==eye or key(pw(c,4))==eye:
        continue
    # Only one torus per NG-conjugacy class of cyclic subgroups is needed.
    for e in (1,5,7,11):
        u = pw(c,e)
        done.update(key(t[u][inv(t)]) for t in NG)
    for t in transport(c,inv(c))[:1]:
        K = closure([v,y,c,t],7800)
        if K is not None and len(K)==7800:
            hits += 1
            print("PSL2(25) generators",[a[B].tolist() for a in (v,y,c,t)],flush=True)
            report("PSL2(25)",K)
print("successful split tori up to N_G(E25)-conjugacy:",hits)
```
