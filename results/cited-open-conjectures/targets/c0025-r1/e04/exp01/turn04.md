```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import numpy as np

# Rebuild in memory: no files from earlier runs are required.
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
        y ^= a[b.bit_length()-1]
        x ^= b
    return y
def orbit(seed, gens, act):
    q = [seed]; ix = {seed:0}
    for x in q:
        for a in gens:
            y = act(a,x)
            if y not in ix:
                ix[y] = len(q); q.append(y)
    return q,ix

p,ix = orbit(1<<23,cols,apply)
n = len(p)
assert n == 1755
one = np.arange(n,dtype=np.uint16)
R = np.array([[ix[apply(a,x)] for x in p] for a in cols],dtype=one.dtype)
triple,_ = orbit(0,R[:2],lambda a,x:int(a[x]))
lines,_ = orbit(tuple(sorted(triple)),R,lambda a,x:tuple(sorted(int(a[b]) for b in x)))
lines = np.array(lines,dtype=one.dtype)
assert lines.shape == (2925,3)

def inv(a):
    b = np.empty_like(a); b[a] = one
    return b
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
T = np.empty((n,n),dtype=one.dtype)
T[0] = one
q = [0]; seen = {0}
for x in q:
    for a in G:
        y = int(a[x])
        if y not in seen:
            seen.add(y); q.append(y); T[y] = a[T[x]]
assert len(q) == n
Ti = np.argsort(T,axis=1).astype(one.dtype)
hs = []; el = [one]; seen = {one.tobytes()}
for _ in range(400):
    x = int(rng.integers(n)); a = G[int(rng.integers(len(G)))]
    h = Ti[a[x]][a[T[x]]]
    if h.tobytes() in seen:
        continue
    hs.append(h); el = [one]; seen = {one.tobytes()}
    for h in el:
        for a in hs:
            v = a[h]; k = v.tobytes()
            if k not in seen:
                seen.add(k); el.append(v)
        assert len(el) <= 10240
    if len(el) == 10240:
        break
assert len(el) == 10240
H = np.array(el)
del el, seen
size = n*len(H)
base = [0]; J = np.arange(len(H))
while len(J)>1:
    b = int(np.count_nonzero(H[J]==one,axis=0).argmin())
    J = J[H[J,b]==b]; base.append(b)
base = np.array(base)
print("Tits order, permutation base:",size,base.tolist(),flush=True)

def transport(x,y,first=False):
    # All t=T[i]H[j] with tx=yt. Equality on a base suffices.
    hx = H[:,x[0]]
    perm = np.argsort(hx)
    edges = np.searchsorted(hx[perm],np.arange(n+1))
    needed = Ti[one,y].astype(np.intp)
    starts = edges[needed]
    lens = edges[needed+1]-starts
    ii0 = np.flatnonzero(lens)
    out = []
    for ids in np.array_split(ii0,max(1,(int(lens.sum())+119999)//120000)):
        ll = lens[ids]
        ii = np.repeat(ids,ll)
        jj = perm[np.arange(len(ii)) + np.repeat(starts[ids]+ll-np.cumsum(ll),ll)]
        for b in base[1:]:
            good = T[ii,H[jj,x[b]]] == y[T[ii,H[jj,b]]]
            ii,jj = ii[good],jj[good]
            if not len(ii):
                break
        if first and len(ii):
            return True
        out.extend(zip(ii.tolist(),jj.tolist()))
    return False if first else out

def power(x,k):
    v = one
    while k:
        if k&1:
            v = x[v]
        x = x[x]; k >>= 1
    return v
def signature(x):
    p = x.tolist(); visited = bytearray(n); c = Counter()
    for i in range(n):
        if not visited[i]:
            j = i; k = 0
            while not visited[j]:
                visited[j] = 1; j = p[j]; k += 1
            c[k] += 1
    return tuple(sorted(c.items()))
def fixedlines(x):
    return int(np.count_nonzero(np.all(np.sort(x[lines],axis=1)==lines,axis=1)))

by = defaultdict(list); rows = []; covered = 0
def insert(x,fast):
    global covered
    sig = signature(x)
    if fast and by[sig]:
        return
    for j in by[sig]:
        if any(transport(u,x,True) for u in rows[j]["test"]):
            return
    m = lcm(*(k for k,_ in sig))
    if m == 1:
        cen = norm = size; test = [one]; phi = 1
    else:
        units = [e for e in range(1,m) if gcd(e,m)==1]
        phi = len(units)
        cen = len(transport(x,x))
        aut = [1]+[e for e in units[1:] if transport(x,power(x,e),True)]
        norm = cen*len(aut)
        rem = set(units); test = []
        while rem:
            e = min(rem); test.append(power(x,e))
            rem.difference_update((a*e)%m for a in aut)
        assert len(test)*len(aut) == phi
    assert norm and size%norm == 0
    mass = size//norm*phi
    by[sig].append(len(rows))
    rows.append(dict(x=x,test=test,m=m,c=cen,N=norm,w=mass,
                     p=dict(sig).get(1,0),l=fixedlines(x)))
    covered += mass
    assert covered <= size

rng = np.random.default_rng(22403)
insert(one,True)
for attempt in range(3500):
    h = H[int(rng.integers(len(H)))]
    x = h if attempt%4 == 0 else T[int(rng.integers(n))][h]
    m = lcm(*(k for k,_ in signature(x)))
    for k in range(1,m):
        if m%k == 0:
            insert(power(x,k),attempt<150)
    if covered == size:
        break
print("cyclic classes, covered, draws:",len(rows),covered,attempt+1,flush=True)
assert covered == size

# Construct the normalizer of a Sylow 5-subgroup, without assuming its
# structure or assuming that the order-5 centralizer has a unique Sylow 5.
x = next(r["x"] for r in rows if r["m"]==5)
cyc = {power(x,i).tobytes() for i in range(5)}
y = next(u for i,j in transport(x,x) for u in [T[i][H[j]]]
         if u.tobytes() not in cyc and np.array_equal(power(u,5),one))
syl = [power(x,i)[power(y,j)] for i in range(5) for j in range(5)]
skeys = {u.tobytes() for u in syl}
assert len(skeys)==25 and size%125!=0
N5 = []
for z in syl[1:]:
    for i,j in transport(x,z):
        t = T[i][H[j]]
        if t[y][inv(t)].tobytes() in skeys:
            N5.append(t)
N5 = np.array(N5)
print("Sylow 5 normalizer order, index:",len(N5),size//len(N5),flush=True)

# Fuse ordinary classes of the actual subgroup into rational classes of G.
def subgroup_marks(K):
    kb = np.argsort(K,axis=1)[:,base]
    ki = np.arange(len(K))[:,None]
    done = set(); counts = Counter()
    for h in K:
        key = tuple(h[base])
        if key in done:
            continue
        cl = set(map(tuple,K[ki,h[kb]]))
        assert not done.intersection(cl)
        done.update(cl)
        possible = by[signature(h)]
        if len(possible)>1:
            possible = [j for j in possible if
                        any(transport(u,h,True) for u in rows[j]["test"])]
        assert len(possible)==1
        counts[possible[0]] += len(cl)
    assert len(done)==sum(counts.values())==len(K)
    marks = []
    for j,r in enumerate(rows):
        f,rem = divmod(counts[j]*size,len(K)*r["w"])
        assert rem == 0
        marks.append(f)
    return marks

marks5 = subgroup_marks(N5)
print("id order centralizer normalizer generator-count fixed1755 fixed2925 fixedSyl5 base-images")
for j,r in enumerate(rows):
    print(j,*(r[k] for k in ("m","c","N","w","p","l")),marks5[j],r["x"][base].tolist())
for name,marks in [("points",[r["p"] for r in rows]),
                   ("lines",[r["l"] for r in rows]),("Sylow5",marks5)]:
    z = [j for j,f in enumerate(marks) if f==0]
    D = sum(rows[j]["w"] for j in z)
    assert sum(r["w"]*f for r,f in zip(rows,marks)) == size
    if name=="lines":
        assert 325*D==89*size
    print(name,"zero rows",z,"D",D,"delta",Fraction(D,size),"325D-89|G|",325*D-89*size)
```
