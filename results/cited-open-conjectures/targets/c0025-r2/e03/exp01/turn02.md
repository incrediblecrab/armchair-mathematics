```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

M = 244823040
N = 8292375
H = 2048*M
G = N*H
I = tuple(range(24))
ALL = (1 << 24)-1
def mul(s,t):
    return tuple(s[i] for i in t)
def inv(s):
    return tuple(sorted(I, key=s.__getitem__))
def canonical(w):
    return w ^ ALL if w >> 23 else w
def permword(p,w):
    return sum(1 << p[i] for i in I if w >> i & 1)

a = tuple((i+1)%23 for i in range(23)) + (23,)
b = list(I)
for c in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for x,y in zip(c,c[1:]+c[:1]):
        b[x-1] = y-1
j = tuple(23 if x==0 else 0 if x==23 else (-pow(x,-1,23))%23 for x in I)
gens = [a,tuple(b),j]

data = """
000102030405060708090a0b0c0d0e0f1011121314151617 1
17160b0f1109130d14051002150712030a040e06080c0100 31878
13030804010511070d15060b09020e160f0a1217140c1000 226688
17000c10120a140e15061103160813040b050f07090d0201 485760
000703040a0615010513020f0c0d17091116100b1408120e 1912680
0b0612090710010f0d170e0a03080014150502160411130c 637560
1609000e15010b050c071210030208060f170414110a0d13 2550240
04070214030512060d1715110b0c090f01081013160e000a 4080384
0b0d0a08160f14090c13170602150e050010120711010403 10200960
0211091013030c0b0716170d000f04120e140805150a0601 10200960
0112141308110907170f0a16000b040e101505020d0c0306 11658240
0a07140911050d0c170b00011013080e160206120f150304 15301440
100a120905110415000c01171408160e13030d0f0706020b 12241152
1615060305010b02000c0d1017040708141209130f110e0a 22256640
0a100e050904110c1715160008140112060f07030d130b02 20401920
17020e12140c161000081305010a15060d0711090b0f0403 20401920
16070c12130d0a010008040217100e030b060914150f1105 34974720
0213151409120a0817100b00010c050f111606030e0d0407 32643072
011012140209110e000d171613080a0c04050b0f06030715 23316480
17010d11130b150f16071204000914050c0610080a0e0302 21288960
"""
strata = [(tuple(bytes.fromhex(s)),int(n)) for s,n in
          (line.split() for line in data.strip().splitlines())]
p = next(q for t,_ in strata for q in [mul(t,t)] if
         q != I and mul(q,q)==I and sum(x==q[x] for x in I)==8)
seen = {p}
queue = [p]
gi = list(zip(gens,map(inv,gens)))
for q in queue:
    for s,si in gi:
        t = mul(s,mul(q,si))
        if t not in seen:
            seen.add(t)
            queue.append(t)
assert len(seen)==11385
strata.append((p,len(seen)))
assert sum(n for _,n in strata)==M
print("missing involution class:",bytes(p).hex(),len(seen),flush=True)

poly = sum(1 << i for i in (0,2,4,5,6,10,11))
cb = [(poly << k) | (1 << 23) for k in range(12)]
code = [0]
for w in cb:
    code += [x^w for x in code]
signs = sorted(w for w in code if not w>>23)
assert len(signs)==2048
def bits(w):
    return np.array([w>>i & 1 for i in I],dtype=np.int64)

# Integral coordinates for sqrt(8)*Lambda.
E = np.eye(24,dtype=np.int64)
columns = ([4*(E[i]-E[23]) for i in range(23)] + [8*E[23]]
           + [2*bits(w) for w in cb] + [np.ones(24,dtype=np.int64)-4*E[23]])
B0 = hermite_normal_form(Matrix(np.column_stack(columns)))
B = np.array(B0.tolist(),dtype=np.int64)
V = np.array((8*B0.inv()).tolist(),dtype=np.int64)
assert np.array_equal(V@B,8*E)
gram = B.T@B
assert np.all(gram%8==0) and np.all(gram.diagonal()%16==0)
weights = 1 << np.arange(24,dtype=np.int64)

# In Lambda/2Lambda, frames are the nonzero singular vectors except
# for the 98,280 classes of opposite pairs of norm-four lattice vectors.
polar = ((gram//8)&1) @ weights
qd = (gram.diagonal()//16)&1
def quad(x):
    v = 0
    while x:
        i = x.bit_length()-1
        x ^= 1<<i
        v ^= int(qd[i]) ^ ((x & int(polar[i])).bit_count() & 1)
    return v
low = np.arange(4096,dtype=np.int32)
ql = np.array([quad(x) for x in range(4096)],dtype=np.uint8)
parity = np.array([x.bit_count()&1 for x in range(4096)],dtype=np.uint8)
frames = np.empty((4096,4096),dtype=bool)
for x in range(4096):
    cross = 0
    for i in range(12):
        if x>>i&1:
            cross ^= int(polar[12+i]) & 4095
    frames[x] = (ql ^ quad(x<<12) ^ parity[low & cross]) == 0
frames = frames.ravel()
assert int(frames.sum())==N+98280+1
frames[0] = False

def remove_minimal(X):
    Y = X@V.T
    assert np.all(Y%8==0)
    z = ((Y//8)&1)@weights
    assert np.all(frames[z]) and len(np.unique(z))==len(z)
    frames[z] = False

remove_minimal(np.array([4*(E[i]+s*E[k]) for i,k in combinations(I,2)
                         for s in (1,-1)]))
octsign = np.array([[1-2*(w>>i&1) for i in range(8)]
                    for w in range(0,256,2) if w.bit_count()%2==0])
for w in code:
    if w.bit_count()==8:
        X = np.zeros((64,24),dtype=np.int64)
        X[:,[i for i in I if w>>i&1]] = 2*octsign
        remove_minimal(X)
sgn = np.array([1-2*bits(w) for w in signs])
for i in I:
    X = sgn.copy()
    X[:,i] *= -3
    remove_minimal(X)
assert int(frames.sum())==N
print("frame indicator constructed; identity fixes",int(frames.sum()),flush=True)

def fixed_frames(p,w):
    if p==I and w==0:
        return N
    signed_B = ((1-2*bits(w))[:,None]*B)[list(inv(p))]
    T = V@signed_B
    assert np.all(T%8==0)
    cols = ((((T//8)&1)^E).T) @ weights
    piv = {}
    kernel = []
    for i,col in enumerate(cols):
        x,u = int(col),1<<i
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = (x,u)
                break
            y,v = piv[k]
            x,u = x^y,u^v
        if not x:
            kernel.append(u)
    K = np.array([0],dtype=np.int32)
    for u in kernel:
        K = np.concatenate((K,K^u))
    f = int(frames[K].sum())
    assert f>0
    return f

def sign_orbits(p):
    left = set(signs)
    shifts = {canonical(w^permword(p,w)) for w in signs}
    while left:
        w = min(left)
        if p==I:
            orb = {w}
            q = [w]
            for x in q:
                for s in gens:
                    y = canonical(permword(s,x))
                    if y not in orb:
                        orb.add(y)
                        q.append(y)
        else:
            orb = {w^u for u in shifts}
        assert orb <= left
        left.difference_update(orb)
        yield w,len(orb)

hist = Counter()
for p,mass in strata:
    row = Counter()
    for w,n in sign_orbits(p):
        row[fixed_frames(p,w)] += n
    assert sum(row.values())==2048
    for k,n in row.items():
        hist[k] += mass*n
    print("stratum",bytes(p).hex(),"mass",mass,"fix:lifts",sorted(row.items()),flush=True)

assert sum(hist.values())==H and hist[N]==1
rank = Fraction(sum(k*n for k,n in hist.items()),H)
assert rank.denominator==1
# Each ambient element fixing k>0 frames occurs in exactly k stabilizers.
ambient = {}
for k,n in hist.items():
    ambient[k],r = divmod(N*n,k)
    assert r==0
D = G-sum(ambient.values())
assert sum(k*n for k,n in ambient.items())==G
print("positive fixed-frame counts in H:",sorted(hist.items()))
print("rank:",rank,"D:",D,"|G|:",G,"delta:",Fraction(D,G))
print("325D-89|G|:",325*D-89*G)
```
