```python
from itertools import product
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 255

# Read a p-column quotient by ROWS. A row is C_(2p), in order L0,R0,L1,R1,...
# Its p-bit word a selects ports 2j+a_j toward the next row. Ports toward
# the preceding row are the complementary choices. This lets one computation
# certify many or all period-p templates, not just individual SAT instances.
def bitmat(p):
    return ((np.arange(1 << p)[:, None] >> np.arange(p)) & 1).astype(np.int8)

def ringwalks(q, p):
    # Cycle target C_q, modulo translations and reflections (fix first edge).
    turns = np.array(list(product((-1, 1), repeat=2*p-2)), dtype=np.int8)
    W = np.empty((len(turns), 2*p), dtype=np.int8)
    W[:, 0] = 0
    W[:, 1] = 1
    W[:, 2:] = (1 + turns.cumsum(axis=1)) % q
    return W[(W[:, -1] == 1) | (W[:, -1] == q-1)]

def kgwalks(p):
    # All row walks into KG(7,3), fixing an ordered first edge by symmetry.
    labels = [z for z in range(128) if z.bit_count() == 3]
    adj = {z: [u for u in labels if not z & u] for z in labels}
    W = []
    def visit(t):
        if len(t) == 2*p:
            if not t[-1] & t[0]:
                W.append(t)
        else:
            for z in adj[t[-1]]:
                visit(t+(z,))
    visit((7, 56))
    return np.array(W, dtype=np.int16)

def kgkey(V):
    # Complete S_7-orbit invariant: the unordered multiset of seven color
    # incidence columns. Encoding sorts and packs them, without any hashing.
    n, p = V.shape
    pw = (1 << np.arange(p)).astype(np.int32)
    I = np.empty((n,7), dtype=np.uint16)
    for c in range(7):
        I[:,c] = ((V >> c) & 1) @ pw
    I.sort(axis=1)
    z = np.zeros(n, dtype=np.int64)
    for c in range(7): z = (z << p) | I[:,c]
    return z

def c5key(V):
    D = (V[:,1:] - V[:,:1]) % 5
    pw = 5 ** np.arange(V.shape[1]-1)
    return np.minimum(D @ pw, ((-D) % 5) @ pw)

def compute(p, target, library):
    kg = target == '7:3'
    key = kgkey if kg else c5key
    if library == 'fullKG':
        W = kgwalks(p)
    elif kg:
        f = np.array([sum(1 << ((i+2*k)%7) for k in range(3)) for i in range(7)])
        W = f[ringwalks(7,p)]
    else:
        W = ringwalks(5,p)
    if kg:
        _, ix = np.unique(kgkey(W), return_index=True) if 14*p < 63 else (None,None)
        # kgkey packs 7 bits per position; for longer rows deduplicate the
        # sorted incidence columns directly, not a possibly overflowing int.
        if ix is None:
            cols = np.stack([((W>>c)&1) @ (1 << np.arange(2*p)) for c in range(7)],axis=1)
            _, ix = np.unique(np.sort(cols,axis=1),axis=0,return_index=True)
        W = W[ix]
    B = bitmat(p)
    nb = len(B)
    comp = nb-1
    slopes = np.roll(B,-1,axis=1)-B
    pred = [np.flatnonzero(np.all(slopes[b]-slopes != 1,axis=1)) for b in range(nb)]
    S = np.array([key(W[:, 2*np.arange(p)+a]) for a in B])
    keys, S = np.unique(S.ravel(), return_inverse=True)
    S = S.reshape((nb,len(W))).astype(np.int32)
    n = len(keys)
    arity = 4 if kg else 2
    degree = arity**p
    print('begin',p,target,library,'row orbits, port orbits, neighbor tests',
          len(W),n,n*degree,flush=True)
    if n*degree > 26000000: return 'size cap'
    choices = np.array(list(product(range(arity),repeat=p)),dtype=np.int8)
    js = np.arange(p)
    if kg:
        N = np.zeros((128,4),dtype=np.int16)
        lab = [z for z in range(128) if z.bit_count()==3]
        for z in lab: N[z] = [u for u in lab if not z&u]
    padded = np.append(keys,np.iinfo(np.int64).max)
    adj = np.empty((n,degree),dtype=np.uint16 if n<65535 else np.int32)
    batch = max(1,24000//degree)
    for i in range(0,n,batch):
        if monotonic()>deadline: return 'time cap building transitions'
        s = keys[i:i+batch]
        if kg:
            V = sum((((s[:,None] >> (c*p+js)) & 1) << c) for c in range(7))
            assert all(int(x).bit_count()==3 for x in np.unique(V))
            Z = N[V[:,None,:],choices[None,:,:]]
        else:
            V = np.zeros((len(s),p),dtype=np.int16)
            V[:,1:] = (s[:,None] // (5**np.arange(p-1))) % 5
            Z = (V[:,None,:] + 2*choices[None,:,:]-1) % 5
        u = key(Z.reshape((-1,p)))
        k = np.searchsorted(keys,u)
        adj[i:i+batch] = np.where(padded[k]==u,k,n).reshape((-1,degree))
    def neighbors(a,active):
        h = np.zeros(n+1,dtype=bool)
        h[adj[np.unique(S[a,active])].ravel()] = True
        return h[:n]

    # G[b] consists of row-color orbits reachable for EVERY legal prefix
    # of the current height ending in b. Intersecting predecessor images
    # gives a sound lower bound on this set, even if not always exact.
    G = np.ones((nb,len(W)),dtype=bool)
    history = []
    for height in range(2,7):
        H = np.array([neighbors(a,G[a]) for a in range(nb)])
        new = np.array([H[pred[b]].all(axis=0)[S[comp^b]] for b in range(nb)])
        counts = new.sum(axis=1)
        history.append((int(counts.min()),int(counts.max())))
        if np.array_equal(new,G):
            print(' common terminal orbits per type (min,max)',history,flush=True)
            if counts.min()>0: return 'CERTIFIED all heights'
            break
        G = new
        if not G.any(): break
    print(' common terminal orbits per type (min,max)',history,flush=True)
    if G.sum(axis=1).min()>0: return 'CERTIFIED height six'

    # If the intersection bound failed, keep exact reachable row sets
    # separately by word, discarding only supersets with the same final type.
    if p>6 or monotonic()>deadline-10: return 'intersection inconclusive'
    succ = [np.flatnonzero(np.all(slopes-slopes[a] != 1,axis=1)) for a in range(nb)]
    size = len(W)
    def pack(v):
        return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
    def unpack(z):
        return np.unpackbits(np.frombuffer(z.to_bytes((size+7)//8,'little'),
                                           dtype=np.uint8),bitorder='little')[:size].view(bool)
    ant = [[(1<<size)-1] for a in range(nb)]
    stop = min(deadline, monotonic()+14)
    for height in range(2,7):
        new = [set() for _ in range(nb)]
        for a in range(nb):
            for z in ant[a]:
                if monotonic()>stop: return 'frontier time cap'
                h = neighbors(a,unpack(z))
                for b in succ[a]:
                    t = pack(h[S[comp^b]])
                    if not t: return 'row library has an uncolorable legal word'
                    new[b].add(t)
        if height==6: return 'CERTIFIED height six by exact frontier'
        ant = []
        for zs in new:
            small = []
            for z in sorted(zs,key=int.bit_count):
                if not any((y&z)==y for y in small): small.append(z)
            ant.append(small)
        print(' exact minimal frontier height',height,'sets',sum(map(len,ant)),flush=True)
    raise AssertionError

def labeled(p):
    A = bitmat(6)
    d = A[:,:-1]-A[:,1:]
    F = 6 + d[None,:,:]-d[:,None,:]
    total = 0
    for extra,sign in (((),1),((4,),-1),((7,),-1),((4,7),1)):
        T = (~np.isin(F,(5,)+extra).any(axis=2)).astype(np.int64)
        total += sign*int(np.trace(np.linalg.matrix_power(T,p)))
    return total

jobs = [(p,'5:2','C5') for p in (3,4,5,6,7)]
jobs += [(p,'7:3','C7rows') for p in (3,4,5,6)]
jobs += [(p,'7:3','fullKG') for p in (3,4,5)]
jobs += [(8,'5:2','C5'),(7,'7:3','C7rows')]
done = set()
for p,target,lib in jobs:
    if monotonic()>deadline-4: break
    if (p,target) in done: continue
    ans = compute(p,target,lib)
    if ans.startswith('CERTIFIED'): done.add((p,target))
    print('RESULT p',p,'eligible labeled',labeled(p),'target',target,'library',lib,ans,
          'elapsed',round(monotonic()-start,1),flush=True)
```
