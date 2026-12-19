```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Test the anchor release itself on the six-circuit Cayley class from the log.
# A cop that can stay permanently at 0 and win with two mobile cops can do
# so AFTER any legal forced contact reply. Translation gives this for every
# anchor, not just for a designated opening or a designated dominating Q.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def translates(A):
    return [sum(1 << (x ^ y) for y in bits(A)) for x in range(32)]

def p6(A):
    def grow(x,left,depth):
        nxt = A[x] & left
        if depth == 5:
            return bool(nxt)
        return any(grow(y,left & ~A[x],depth+1) for y in bits(nxt))
    return grow(0,0xfffffffe,1)

S0 = (1,2,4,8,16,31)
base = sum(1 << x for x in S0)
extra = sorted(set(range(1,32))-set(S0))
ei = {v:i for i,v in enumerate(extra)}
perms = []
for p in permutations(S0):
    def image(x):
        y = 0
        for i in bits(x):
            y ^= p[i]
        return y
    assert image(31) == p[5]
    perms.append([ei[image(x)] for x in extra])
perms = np.array(perms,dtype=np.uint32)
look = []
decode = []
for j in range(0,25,8):
    k = min(8,25-j)
    tab = np.zeros((1 << k,len(perms)),dtype=np.uint32)
    raw = [0]*(1 << k)
    for m in range(1,1 << k):
        b = m & -m
        q = j+b.bit_length()-1
        tab[m] = tab[m^b] | (np.uint32(1) << perms[:,q])
        raw[m] = raw[m^b] | (1 << extra[q])
    look.append(tab)
    decode.append(raw)

flags = bytearray(1<<25)
seen = np.frombuffer(flags,dtype=np.uint8)
hist = Counter()
graphs = []
z = 0
full = 0xffffffff
while z >= 0:
    chunks = (z&255,(z>>8)&255,(z>>16)&255,z>>24)
    orbit = look[0][chunks[0]] | look[1][chunks[1]] | look[2][chunks[2]] | look[3][chunks[3]]
    seen[orbit] = 1
    s = base | sum(L[k] for L,k in zip(decode,chunks))
    N = translates(s|1)
    hist['circuit orbits'] += 1
    # By translation a dominating triple, if present, can contain 0.
    if all(((full ^ (N[0] | N[i])) & ~N[j]) for i,j in combinations(range(1,32),2)):
        hist['gamma>=4'] += 1
        A = [v ^ (1<<i) for i,v in enumerate(N)]
        if not p6(A):
            hist['also P6-free'] += 1
            graphs.append((s,N))
    z = flags.find(b'\0',z+1)
print("independent census",dict(hist),flush=True)
assert len(graphs)==35

def games(s,N):
    n = len(N)
    js = [list(bits(v)) for v in N]
    lookup = [np.array([np.bitwise_or.reduce([N[x+j] for x in bits(v)],initial=0,
                                             dtype=np.uint32)
                        for v in range(256)],dtype=np.uint32) for j in (0,8,16,24)]
    def reach(T):
        return (lookup[0][T&255] | lookup[1][(T>>8)&255] |
                lookup[2][(T>>16)&255] | lookup[3][T>>24])
    def reduce_axis(R,axis):
        W = np.moveaxis(R,axis,0)
        return np.moveaxis(np.stack([np.bitwise_and.reduce(W[j],axis=0) for j in js]),0,axis)
    V = np.array(N,dtype=np.uint32)
    initial = np.uint32(full ^ N[0]) & ~(V[:,None] | V[None,:])
    tri = np.triu_indices(32)
    def anchored(relay):
        T = initial.copy()
        hist = []
        while True:
            hist.append(sum(int(x).bit_count() for x in T[tri]))
            R = reach(T)
            Y = reduce_axis(R,1)
            U = T & reduce_axis(Y,0)
            if relay:
                # The cop on 0 may leave if exactly one mobile cop replaces
                # it. Moves after deleting the distinguished 0 are either
                # ordinary, or have one 0-neighbor -> 0-neighbor relay.
                w = np.bitwise_and.reduce(Y[js[0]],axis=0)
                U[js[0],:] &= w[None,:]
                U[:,js[0]] &= w[:,None]
            if np.array_equal(U,T):
                return T,hist
            T = U
    T,h = anchored(False)
    if not T.any():
        return h,None,None
    T,hr = anchored(True)
    if not T.any():
        return h,hr,None
    if np.bitwise_or.reduce(V[js[0]]) != full:
        return h,hr,'not a dominating star'
    # T is for anchor 0. Translate by b to test permanent occupation of b.
    failures = {}
    for b in bits(s):
        bad = []
        for r in bits(full ^ (N[0]|N[b])):
            contacts = list(bits(N[r]&s))
            assert contacts
            for q in contacts:
                t0 = int(T[b,q])
                tb = sum(1<<(x^b) for x in bits(int(T[b,q^b])))
                if not (N[r] & t0 & tb):
                    break
            else:
                bad.append(r)
        failures[b] = bad
    return h,hr,failures

summary = Counter()
ex = {}
hard = []
for s,N in graphs:
    h,hr,f = games(s,N)
    sig = (len(h)-1, h[-1]!=0, None if hr is None else (len(hr)-1,hr[-1]!=0))
    summary[sig] += 1
    ex.setdefault(sig,(tuple(bits(s)),h,hr))
    if f is not None:
        hard.append((tuple(bits(s)),f))
print("(rounds with literal stationary cop, evasion, optional relay result) -> count",
      dict(summary),flush=True)
print("representatives (differences, stationary and relay state histories)",ex,flush=True)
print("graphs surviving single-anchor tests; for each spoke, initial robber vertices "
      "defeating every contact and either subsequent permanent-anchor choice",hard,flush=True)
```
