```python
import itertools, math, time
from collections import Counter
import numpy as np

start = time.monotonic()

# Threshold control: B is the Boolean 5-cube, with coordinate 6 zero.
# Exhaust all zero-total 17-outsider multisets on the punctured sixth axis.
def add(a, b):
    return a ^ b ^ (((a & b) & 0x1555) << 1)
def neg(a):
    return a ^ ((a & 0x1555) << 1)
def indexed(seq, rank, top):
    v = np.arange(4**rank, dtype=np.int32)
    D = np.zeros((top+1, len(v)), dtype=np.int64)
    D[0,0] = 1
    for i,b in enumerate(seq):
        k = min(i+1, top)
        D[1:k+1] += D[:k, add(v, neg(b))]
    return D
cube = [sum(((x>>i)&1) << (2*i) for i in range(5)) for x in range(32)]
D = indexed(cube, 5, 28)
best = None
tried = 0
for a in range(18):
    for b in range(18-a):
        c = 17-a-b
        if (a+2*b+3*c)%4: continue
        E = [1]*a+[2]*b+[3]*c
        Q = indexed(E, 1, 16)
        parts = tuple(int(D[28-j,0])*int(Q[j,0]) for j in (0,4,8,12,16))
        assert parts[0] == parts[-1] == 0
        z = (sum(parts), (a,b,c), parts)
        if best is None or z < best: best = z
        tried += 1
a,b,c = best[1]
S = cube + [(4-t)*1024+4096 for t in [1]*a+[2]*b+[3]*c]
direct = int(indexed(S, 7, 28)[28,0])
assert direct == best[0]
print("Boolean-5-cube control: holes", 4096-np.count_nonzero(D[20]),
      "eligible axis profiles", tried, "minimum, multiplicities, layers", best,
      "unrestricted indexed N28", direct, flush=True)

# Exhaust the family where all fibre differences lie in ONE primitive
# vertical cyclic line L, with arbitrary absolute labels. Modulo L the two
# terms at x have the same fifth coordinate f(x). If three designated
# primitive-difference sites are singletons, their switches cover L.
# Thus it suffices to realize 0 and some nonzero even h in C4^5 in each
# of lengths 8,12,16 by such choices. The inverse image of {0,h} is
# K=C4+C2, and D((H/K)+C4)=17, exactly the number of outsiders.
ALL = 65535
X = [sum(((x>>i)&1)<<(2*i) for i in range(4)) for x in range(16)]
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b
H = [0]*65536
pop = np.array([s.bit_count() for s in range(65536)], dtype=np.uint8)
for s in range(1,65536):
    b = s & -s
    H[s] = add(H[s-b], X[b.bit_length()-1])
# Each row represents choosing the sites in s once and those in t twice.
# h indexes the 16 even horizontal targets after division by two.
raw = [[[] for _ in range(16)] for k in (8,12,16)]
for s in sorted(range(65536), key=int.bit_count, reverse=True):
    n = s.bit_count()
    if n < 3 or n%2 or H[s]&85: continue
    base = sum(((H[s]>>(2*i+1))&1)<<i for i in range(4))
    xs = list(bits(ALL^s))
    for ix,k in enumerate((8,12,16)):
        d = (k-n)//2
        if not 0 <= d <= len(xs): continue
        for dbl in itertools.combinations(xs,d):
            h,t = base,0
            for x in dbl:
                h ^= x
                t |= 1<<x
            raw[ix][h].append((s,t))
tables = [[np.asarray(r,dtype=np.uint16).T.copy() for r in row] for row in raw]
del raw

four = np.array([s for s in range(65536) if s.bit_count()==4], dtype=np.uint16)
assert len(four)==1820
FULL = (1<<1820)-1
cover = {}
for row in tables:
    for s,t in row:
        for v in np.unique(s):
            v=int(v)
            if v not in cover:
                cover[v]=int.from_bytes(np.packbits(pop[v&four]>=3,bitorder="little"),"little")

# An affine shear normalizes f on 0 and the four unit vectors. Reflection,
# coordinate permutation and negation give further equivalent profiles.
# The zero-total condition requires sum f even, giving 4^11/2 tables.
frame=[0,1,2,4,8]
free=[x for x in range(16) if x not in frame]
A=np.array([[(x>>i)&1 for i in range(4)] for x in range(16)],dtype=np.int16)
perms=np.array([[t^sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)]
                for pi in itertools.permutations(range(4)) for t in range(16)])
powers=4**np.arange(11,dtype=np.int32)
digits=np.arange(11,dtype=np.uint32)*2
def orbit(f):
    g=f[perms]
    slope=g[:,[1,2,4,8]]-g[:,0,None]
    g=(g[:,free]-g[:,0,None]-slope@A[free].T)&3
    return np.unique(np.concatenate([g@powers,((-g)&3)@powers]))
half=np.array([[(x>>j)&1 for j in range(8)] for x in range(256)],dtype=np.int16)
six_extensions=[sum(1<<j for j in np.flatnonzero((four&s)==four).tolist())
                for s in range(65536) if s.bit_count()==6]

def test(f):
    lo,hi=half@f[:8],half@f[8:]
    fs=((hi[:,None]+lo)&3).astype(np.uint8).ravel()
    def certificates(ix,h,v):
        s,t=tables[ix][h]
        good=s[((fs[s]+2*fs[t])&3)==v]
        # Consecutive rows with the same singleton mask certify the same U.
        if len(good)>1:
            good=good[np.r_[True,good[1:]!=good[:-1]]]
        u=0
        for m in good:
            u |= cover[int(m)]
            if u==FULL: break
        return u
    def common(h,v):
        u=FULL
        for ix in (0,2,1):
            u &= certificates(ix,h,v)
            if not u: break
        return u
    zero=common(0,0)
    second=0
    for h in range(16):
        for v in (0,2):
            if h or v:
                second |= common(h,v)
                if (second&zero)==zero: return FULL^(second&zero)
    return FULL^(second&zero)

seen=np.zeros(4**11,dtype=bool)
stats=Counter(); worst=None; first6=None
for code in range(4**11):
    if seen[code] or (code&0x155555).bit_count()%2: continue
    f=np.zeros(16,dtype=np.int16)
    f[free]=(code>>digits)&3
    orb=orbit(f)
    assert not np.any(seen[orb])
    seen[orb]=True
    w=len(orb)
    bad=test(f)
    n=bad.bit_count()
    n6=sum((u&bad)==u for u in six_extensions) if n>=15 else 0
    stats["orbits"]+=1
    stats["normalized profiles"]+=w
    stats["all four-sets pass"]+=w*(not n)
    stats["uncertified (f,four-set)"]+=w*n
    stats["six-sets with no passing four-subset"]+=w*n6
    if worst is None or n>worst[0]:
        worst=(n,f.tolist(),int(four[next(bits(bad))]) if bad else None)
    if n6 and first6 is None: first6=f.tolist()
    if stats["orbits"]%100==0 and time.monotonic()-start>228: break
print("cyclic-line search: complete",stats["normalized profiles"]==4**11//2,
      dict(stats),"worst (number of missed four-sets, f, first mask)",worst,
      "first residual six-set profile",first6,"elapsed",round(time.monotonic()-start,1),
      flush=True)
```
