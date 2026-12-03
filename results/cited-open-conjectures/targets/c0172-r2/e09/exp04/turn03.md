```python
from itertools import product
from pathlib import Path
import numpy as np

def build_tables():
    rim = (2,0,3,6,7,4)
    faces = [(0,1,2),(0,1,3),(1,2,4),(1,3,4),
             (3,4,5),(3,5,6),(4,5,7),(5,6,7)]
    C = np.array([(0,r,*x) for r in range(2) for x in product(range(4),repeat=6)],
                 dtype=np.uint8).T.copy()
    bits = (1 << C).astype(np.uint8)
    pc = np.array([x.bit_count() for x in range(16)],np.uint8)
    rows = []
    for sign,shift in product((1,-1), range(6)):
        order = [rim[(shift+sign*i)%6] for i in range(6)]+[1,5]
        F = [tuple(order.index(v) for v in f) for f in faces]
        N = [set() for _ in range(8)]
        R = np.zeros(C.shape[1],np.uint16)
        cov = [0]*256
        for j,(a,b,c) in enumerate(F):
            for v in (a,b,c): N[v].update({a,b,c}-{v})
            R |= ((C[a]!=C[b]) & (C[a]!=C[c]) & (C[b]!=C[c])).astype(np.uint16)<<j
        for m in range(1,256):
            j = (m & -m).bit_length()-1
            cov[m] = cov[m^(1<<j)] | sum(1<<v for v in F[j])
        S = [np.bitwise_or.reduce(bits[sorted(n)],axis=0) for n in N]
        B = np.zeros(C.shape[1],np.uint16)
        for v in (3,4,6,7):
            B |= (pc[S[v]]<min(3,len(N[v]))).astype(np.uint16)<<v
        def status(v,h):
            t = np.zeros(C.shape[1],np.int16)
            for x in range(4):
                z = (pc[S[v]]==2) & (C[h]!=x) & ((S[v] & (1<<x))!=0)
                t[z] = 1+x-(C[h,z]<x).astype(np.int16)
            t[pc[S[v]]>=3] = 4
            return t
        left,right = status(5,0),status(2,1)
        idx = ((C[1].astype(np.int16)*4+C[5])*4+C[2])*25
        for m in range(256):
            valid = ((R&m)==m) & ((B & (255^cov[m]))==0)
            a,b = (4 if cov[m]&32 else left),(4 if cov[m]&4 else right)
            t = np.bincount((idx+5*a+b)[valid],minlength=800).reshape(2,4,4,5,5)>0
            t[:,:,:,:4,:] |= t[:,:,:,4:5,:]
            t[:,:,:,0,:] |= t.any(axis=3)
            t[:,:,:,:,:4] |= t[:,:,:,:,4:5]
            t[:,:,:,:,0] |= t.any(axis=4)
            rows.append(np.packbits(t.ravel(),bitorder='little'))
    return np.array(rows)

path = Path('square_collar_tile_tables_v1.npz')
if path.exists():
    with np.load(path) as f:
        A = f['tables']
else:
    A = build_tables()
U,first,wt = np.unique(A,axis=0,return_index=True,return_counts=True)
n = len(U)
assert A.shape==(3072,100) and n==39
T = np.unpackbits(U,axis=1,bitorder='little').reshape(n,2,4,4,5,5)
K = np.array([[s==4 or a==4 or (s!=0 and a!=0 and s!=a)
               for a in range(5)] for s in range(5)],np.uint8)

# With fixed inner colors, a state is (shared outer color, incoming promise).
# All ranks refer to the same actual palette on both shores of a spoke.
from functools import lru_cache
@lru_cache(None)
def matrices(l,r):
    order = [l]+([r] if r!=l else [])+[x for x in range(4) if x not in (l,r)]
    p = [order.index(x) for x in range(4)]
    def ranks(h):
        return [0]+[1+p[x]-int(p[h]<p[x]) for x in range(4) if x!=h]+[4]
    t = T[:,int(l!=r)].take(p,axis=1).take(p,axis=2)
    t = t.take(ranks(l),axis=3).take(ranks(r),axis=4)
    return (np.einsum('nxyab,sa->nxsyb',t,K)>0).reshape(n,20,20).astype(np.uint8)

@lru_cache(None)
def halves(a,b,c,flip):
    q = (matrices(a,b)[:,None] @ matrices(b,c)[None,:])!=0
    q = q.reshape(n*n,20,20)
    if flip: q = q.transpose(0,2,1)
    packed = np.packbits(q.reshape(n*n,400),axis=1,bitorder='little')
    u,i = np.unique(packed,axis=0,return_inverse=True)
    return [int.from_bytes(row.tobytes(),'little') for row in u],i.ravel()

words = [w for w in product(range(4),repeat=4) if w[0]==0
         and all(w[i]<=1+max(w[:i]) for i in range(1,4)) and len(set(w))<4]
langs = np.zeros((n*n,n*n),np.uint16)
for j,(a,b,c,d) in enumerate(words):
    P,ip = halves(a,b,c,False)
    Q,iq = halves(c,d,a,True)
    # Positive trace of the cyclic product iff the two half-products
    # have a common ordered pair of states after transposing the second.
    join = np.array([[bool(x&y) for y in Q] for x in P],np.uint16)
    langs |= join[ip[:,None],iq[None,:]] << j

wt = wt.astype(np.uint64)
halfwt = (wt[:,None]*wt[None,:]).ravel()
weights = halfwt[:,None]*halfwt[None,:]
freq = np.zeros(1<<14,np.uint64)
np.add.at(freq,langs.ravel(),weights.ravel())
assert int(freq.sum())==3072**4
profiles = {i:int(v) for i,v in enumerate(freq) if v}
hist = {}
for i,v in profiles.items():
    hist[i.bit_count()] = hist.get(i.bit_count(),0)+v
def show(mask):
    return [''.join(map(str,w)) for j,w in enumerate(words) if mask>>j&1]
print("raw collars, distinct table quadruples, distinct nonrainbow languages:",
      int(freq.sum()),n**4,len(profiles))
print("nonrainbow language size -> raw collars:",sorted(hist.items()))
print("accepted by every collar:",show(int(np.bitwise_and.reduce(list(profiles)))))
print("attainments per word:",[(show(1<<j)[0],sum(v for i,v in profiles.items() if i>>j&1))
                              for j in range(14)])
z = min(profiles,key=lambda i:(i.bit_count(),i))
pos = int(np.argmax((langs==z).ravel()))
ids = np.unravel_index(pos,(n,n,n,n))
def decode(row):
    return (1 if row<1536 else -1, (row//256)%6, hex(int(row)%256))
print("minimum example (sign, shift, mark mask) in cyclic order:",
      [decode(first[i]) for i in ids], "language:",show(z))
```

