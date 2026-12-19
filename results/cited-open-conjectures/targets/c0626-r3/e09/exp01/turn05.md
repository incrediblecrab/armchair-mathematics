```python
from itertools import combinations
from collections import Counter
import base64, struct, zlib
import numpy as np

blob = "c-mc)(Fwya3`Fg;{SQS0wABJZ6GR(m|7qGd#JxKVfrlgMaZ!5f<2=TBFCDnrQ+N|z@4_GCz3-j*bwl13>}TzG2#0VHTXW$gcC7cK-i4FcaQ<MfcdQTb3-Jr_3-Jr_OYuqZN%2YXsrC!MklClir^Kho$Id)WnD1e}op~uIG4&7W7t$}KKB?a2dpPB}j{W-Y(`3Cb;^{v*iK)NAK21(y!}*xsdhI9FyZE{IxcE5v82t~ElbGIj@-fPDz4DDO$a5eU"
cases = [("11115555", h) for h in struct.iter_unpack("<8H", zlib.decompress(base64.b85decode(blob)))]
assert len(cases) == 66
cases += [
    ("03343443",(0,3,3,4,3,64,1024,3)),
    ("11133555",(1,1,1,33,3,5,1280,1280)),
    ("11133555",(1,1,1,33,258,5,5,1280)),
    ("11133555",(1,1,1,33,258,1280,1280,1280)),
    ("11133555",(1,1,1,4368,3,80,1280,20480)),
    ("11153355",(1,1,1,5,18,528,80,80)),
    ("22333344",(2,2,3,3,3,3,64,1024)),
    ("33333333",(3,3,3,3,3,48,768,12288)),
    ("11151555",(1,1,1,5,1,5,5,545)),
    ("11151555",(1,1,1,5,1,80,1280,20480)),
    ("11151555",(1,1,1,80,1,80,1280,1280)),
]
n = 17
N = 1<<n
z = np.arange(N,dtype=np.uint32)
T = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def weight(a):
    return T[a&255]+T[(a>>8)&255]+T[(a>>16)&255]
degree = weight(z)
R = np.flatnonzero(degree==11)
def anf(y):
    f = y.copy()
    for i in range(n):
        v = f.reshape(-1,2,1<<i)
        v[:,1,:] ^= v[:,0,:]
    return f
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def elim(rows):
    d = {}
    for v in rows:
        while v:
            j = v.bit_length()-1
            if j not in d:
                d[j] = v
                break
            v ^= d[j]
    return d
def table(B):
    t = [0]
    for b in B:
        t += [a^b for a in t]
    return t

def certify(profile,hist):
    labels = [(a,t) for a,b in enumerate(hist) for t in range(4) for _ in range((b>>(4*t))&15)]
    assert [sum(a==i for a,t in labels) for i in range(8)]==list(map(int,profile))
    cols = [8|a|(t<<4) for a,t in labels]
    d = {}; free = []
    for i,c in enumerate(cols):
        b = 1<<i
        while c:
            j = c.bit_length()-1
            if j not in d:
                d[j] = (c,b)
                break
            u,v = d[j]; c ^= u; b ^= v
        if not c:
            free.append(b)
    assert len(free)==18 and free[-1]>>23
    X = np.array(table(free[:-1]),dtype=np.uint32)
    F = (weight(X)&7)==4
    C = [(weight(X&sum(1<<i for i,(a,t) in enumerate(labels) if (a>>j)&1))&2)==0 for j in range(3)]
    base = anf(F&C[0]&C[1]&C[2])
    assert not base[degree>=12].any()
    A = np.empty((len(R),52),dtype=np.uint8)
    A[:,0] = base[R]
    for j in range(3):
        part = anf(F&C[(j+1)%3]&C[(j+2)%3])
        assert not part[degree>10].any()
        for i in range(n):
            A[:,1+n*j+i] = ((R>>i)&1)*part[R^(1<<i)]
    d = elim(int.from_bytes(r.tobytes(),"little") for r in np.packbits(A,axis=1,bitorder="little"))
    if 0 in d:
        return "degree11",len(d)-1,0,0
    def solve(v):
        for j,r in sorted(d.items()):
            v |= ((v&r).bit_count()%2)<<j
        return v>>1
    h = solve(1)
    H = [solve(1<<i) for i in range(1,52) if i not in d]
    m = len(H)
    # A multilinear polynomial of degree <=3 is determined by its values
    # at vectors of weight <=3, by Boolean Mobius inversion.
    E = np.array([sum(1<<i for i in J) for k in range(4) for J in combinations(range(m),k)],dtype=np.uint64)
    one = (1<<len(E))-1
    Ebits = [pack((E>>i)&1) for i in range(m)]
    lookup = []
    for j in range(3):
        B = []
        for i in range(n):
            b = 1<<(j*n+i)
            v = one if h&b else 0
            for t,col in zip(H,Ebits):
                if t&b: v ^= col
            B.append(v)
        lookup.append((table(B[:8]),table(B[8:])))
    def hit(y):
        r = one
        for j,(lo,hi) in enumerate(lookup):
            r &= lo[y&255]^hi[y>>8]^(one if C[j][y] else 0)
        return r
    bad = np.flatnonzero(F)
    # Try a one-indexed-subset witness first.
    forced = F.copy()
    for j in range(3):
        forced &= C[j]^((weight(z&((h>>(j*n))&(N-1)))&1)!=0)
    for r in elim((b>>(j*n))&(N-1) for b in H for j in range(3)).values():
        forced &= (weight(z&r)&1)==0
    if forced.any():
        y = int(np.flatnonzero(forced)[0])
        assert hit(y)==one
        return "one subset",len(d),1,1
    # Produce a parity certificate without relaxing any product: a list of
    # original indexed subsets whose indicators XOR to the constant one.
    piv = {}; selected = []
    goal = one; expression = 0
    for tries,y0 in enumerate(np.random.default_rng(42).permutation(bad),1):
        y = int(y0); v = hit(y); t = 1<<len(selected)
        while v:
            k = v.bit_length()-1
            if k not in piv:
                piv[k] = (v,t); selected.append(y)
                break
            a,b = piv[k]; v ^= a; t ^= b
        while goal and goal.bit_length()-1 in piv:
            a,b = piv[goal.bit_length()-1]; goal ^= a; expression ^= b
        if not goal:
            cert = [y for i,y in enumerate(selected) if expression>>i&1]
            check = 0
            for y in cert:
                assert F[y] and int(X[y]).bit_count() in (4,12,20)
                check ^= hit(y)
            assert check==one
            return "parity certificate",len(d),len(cert),tries
    raise AssertionError(("parity certificate not found",profile,hist))

stats = Counter()
byprofile = {}
for p,hist in cases:
    method,rank,length,tries = certify(p,hist)
    stats[method] += 1
    byprofile.setdefault((p,method),[]).append((rank,length,tries))
for key,vals in sorted(byprofile.items()):
    print(*key,"classes",len(vals),"linear ranks",sorted(set(v[0] for v in vals)),
          "certificate length range",(min(v[1] for v in vals),max(v[1] for v in vals)),
          "max rows tried",max(v[2] for v in vals))
print("total",dict(stats))

mods = (4,4,4,2,2)
zero = (0,)*5
basis = [tuple(int(i==j) for j in range(5)) for i in range(5)]
S = [zero]*11+[e for e,m in zip(basis,mods) for _ in range(m-1)]
dp = np.zeros((13,)+mods,dtype=np.int64)
dp[(0,)+zero] = 1
for i,g in enumerate(S):
    for k in range(min(12,i+1),0,-1):
        dp[k] += np.roll(dp[k-1],g,axis=tuple(range(5)))
print("sharpness: length",len(S),"F(12,0)",int(dp[(12,)+zero]),
      "one-term extensions",dp[11].size,"indexed 12-sum count range",(int(dp[11].min()),int(dp[11].max())))
```
