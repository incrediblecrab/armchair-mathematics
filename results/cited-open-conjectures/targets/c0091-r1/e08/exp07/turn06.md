```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Decide whether EVERY cyclic row word has a repair in at least one phase.
# Anchor the colour assignment in row zero, but keep ALL anchors in
# parallel. A forward and backward word are compatible iff their sets
# of (phase, anchor, cut state) intersect. This permits exact antichain
# minimization at each depth, not just sampling words or selecting an anchor.
P = range(4)
pairs = [(a,b) for a,b in product(P,repeat=2) if a!=b]
states = list(product(pairs,repeat=2))
ix = {s:i for i,s in enumerate(states)}
N = len(states)
def build(q):
    f,g,l,r = q>>3,(q>>2)&1,(q>>1)&1,q&1
    L,I,J,R = 1-f,f,3-g,2+g
    A,B = [0]*N,[0]*N
    starts = {}
    for row in states:
        c = sum(row,())
        if c[L]<2 or c[R]<2 or c[I]==c[J]: continue
        H = [0]*4
        H[L],H[I],H[J],H[R] = l,c[J],c[I],r
        opt = [[z for z in P if z!=c[i] and len({c[i^1],H[i],z})==2]
               for i in range(4)]
        aa = sum(1<<ix[((a,c[0]),(b,c[2]))] for a,b in product(*opt[::2]))
        bb = sum(1<<ix[((c[1],a),(c[3],b))] for a,b in product(*opt[1::2]))
        starts[c] = aa,bb
        for a,b,d,e in product(*opt):
            s,t = ix[((a,c[0]),(d,c[2]))],ix[((c[1],b),(c[3],e))]
            A[s] |= 1<<t
            B[t] |= 1<<s
    return tuple(A),tuple(B),starts
data = list(map(build,range(16)))
assert all(sum(a.bit_count() for a in A)==416 for A,B,D in data)
M = [A for A,B,D in data]+[B for A,B,D in data]
@lru_cache(maxsize=200000)
def image(s,t):
    A = M[t]
    z = 0
    while s:
        b = s & -s
        z |= A[b.bit_length()-1]
        s ^= b
    return z
def packed(T):
    return int.from_bytes(b''.join(a.to_bytes(18,'little') for a in T),'little')

# Bit-sliced index: posting i contains EXACTLY the inputs having bit i.
def postings(Z,nbytes):
    arr = np.frombuffer(b''.join(z.to_bytes(nbytes,'little') for z in Z),
                        dtype=np.uint8).reshape(len(Z),nbytes)
    bits = np.unpackbits(arr,axis=1,bitorder='little')
    return [int.from_bytes(b.tobytes(),'little') for b in
            np.packbits(bits.T,axis=1,bitorder='little')]

def minimal(Ts):
    D = {packed(t):t for t in Ts}
    Z = sorted(D,key=lambda z:(z.bit_count(),z))
    n,k = len(Z),len(D[Z[0]])*18
    keep = []
    if n<300:
        for z in Z:
            if not any((x&z)==x for x in keep):
                keep.append(z)
    else:
        pos = postings(Z,k)
        live = (1<<n)-1
        for i,z in enumerate(Z):
            mask = 1<<i
            if not live & mask: continue
            keep.append(z)
            others = live ^ mask
            zz = z
            while zz and others:
                b = zz & -zz
                others &= pos[b.bit_length()-1]
                zz ^= b
            live ^= others | mask
    return [D[z] for z in keep]

def check(F,B):
    Z = list(map(packed,B))
    pos = postings(Z,18*len(B[0]))
    full = (1<<len(B))-1
    for t in F:
        z = packed(t)
        missing = full
        while z and missing:
            b = z & -z
            missing &= ~pos[b.bit_length()-1]
            z ^= b
        if missing: return False
    return True

start = monotonic()
# At the first row the two independently selectable exterior phases
# normalize both input exterior bits to zero. A simultaneous phase toggle
# is palette symmetry 0<->1; hence just test phases 00 and 01. Vertical
# reflection reverses the word and complements BOTH flip bits.
for first in (0,4):
    begin = [[],[]]
    phases = []
    for ph in (0,1):
        for c,(a,b) in data[first^ph][2].items():
            if next(v for v in c if v>=2)!=2: continue  # normalize 2<->3
            phases.append(ph)
            begin[0].append(b)
            begin[1].append(a)
    F,B = [tuple(begin[0])],[tuple(begin[1])]
    print("first flips",first>>3,(first>>2)&1,"joint anchor count",len(phases),
          "height1",check(F,B),flush=True)
    t0 = monotonic()
    for d in range(1,16):
        if monotonic()-t0>94 or monotonic()-start>210 or max(len(F),len(B))>4500:
            print("stopped before depth",d,flush=True)
            break
        fn,bn = [minimal({tuple(image(x,off+(q^ph)) for x,ph in zip(t,phases))
                          for q in range(16) for t in side})
                 for side,off in ((F,0),(B,16))]
        print("depth",d,"minima",len(fn),len(bn),
              "universal at heights",2*d,check(fn,B),2*d+1,check(fn,bn),
              "F/B fixed",set(F)==set(fn),set(B)==set(bn),flush=True)
        if set(F)==set(fn) and set(B)==set(bn): break
        F,B = fn,bn
```
