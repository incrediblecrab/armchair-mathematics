```python
import numpy as np
from collections import Counter

F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)
I = np.eye(9, dtype=np.uint8)
def mat(rows):
    return np.array([list(map(int,r)) for r in rows.split()],dtype=np.uint8)
U = mat("000000001 100000003 010000000 001000003 000100003 000010002 000001002 000000100 000000012")
S = mat("120101111 003031000 030033000 033023100 023032000 022003000 002110000 020021001 012002010")
R = [mat(s) for s in (
    "331310331 022111333 132232321 020002101 313312202 133121311 330000332 221230031 101212312",
    "001232231 300133222 110200012 313311310 102123131 031202101 000332323 012330120 212232003")]
def mul(a,b):
    return np.bitwise_xor.reduce(F[a[..., :, :,None],b[...,None,:,:]],axis=-2)
def power(a,n):
    r = I.copy()
    while n:
        if n&1:
            r = mul(r,a)
        a = mul(a,a)
        n //= 2
    return r
def norm(a):
    flat = a.reshape(-1,81)
    lead = flat[np.arange(len(flat)),np.argmax(flat!=0,axis=1)]
    assert np.all(lead)
    return F[bar[lead,None],flat].reshape(a.shape)
def ident(a):
    return np.array_equal(norm(a),I)

# Index all projective points once. idx also identifies noncanonical vectors
# with their canonical representative, so membership sifting needs no search.
weights = 4**np.arange(9,dtype=np.int32)
raw = np.arange(4**9,dtype=np.int32)
v = ((raw[:,None] >> (2*np.arange(9))) & 3).astype(np.uint8)
lead = v[raw,np.argmax(v!=0,axis=1)]
pts = v[lead==1].copy()
idx0 = np.full(len(v),-1,dtype=np.int32)
idx0[pts @ weights] = np.arange(len(pts))
idx = idx0[F[bar[lead,None],v] @ weights]
assert len(pts)==87381 and idx[0]==-1

def perm(g):
    return np.concatenate([idx[mul(g,w[:,:,None])[:,:,0] @ weights]
                           for w in np.array_split(pts,24)])
def orbits(pp):
    unused = np.ones(len(pts),dtype=bool)
    ans = []
    while np.any(unused):
        root = int(np.flatnonzero(unused)[0])
        layer = np.array([root])
        unused[root] = False
        length = 1
        while len(layer):
            nxt = np.unique(pp[:,layer])
            layer = nxt[unused[nxt]]
            length += len(layer)
            unused[layer] = False
        ans.append((length,root))
    return sorted(ans)

def generated(gens,limit):
    found = {I.tobytes()}
    layer = np.array([I])
    while len(layer):
        new = []
        for g in gens:
            for start in range(0,len(layer),512):
                for a in norm(mul(g,layer[start:start+512])):
                    key = a.tobytes()
                    if key not in found:
                        found.add(key)
                        new.append(a)
                        if len(found)>limit:
                            raise ValueError(f"stabilizer exceeds {limit}")
        layer = np.array(new,dtype=np.uint8)
    return found

def model(r,tag):
    gs = [U,S,r]
    gi = [power(U,18),S,mul(r,r)]
    assert all(ident(mul(x,y)) for x,y in zip(gs,gi))
    pp = np.array([perm(g) for g in gs])
    assert all(len(np.unique(p))==len(pts) for p in pp)
    oo = orbits(pp)
    print(tag,"projective orbit lengths",sorted(Counter(n for n,v in oo).items()),flush=True)
    n,base = oo[0]
    assert 50232960%n==0
    limit = 50232960//n

    # Transversals t_i and their inverses for the smallest projective orbit.
    pos = np.full(len(pts),-1,dtype=np.int32)
    pos[base] = 0
    tq = np.empty(n,dtype=np.int32)
    ts = np.empty((n,9,9),dtype=np.uint8)
    ti = np.empty_like(ts)
    tq[0],ts[0],ti[0] = base,I,I
    length = 1
    for i in range(n):
        assert i<length
        for g in range(3):
            dest = pp[g,tq[i]]
            if pos[dest]==-1:
                pos[dest] = length
                tq[length] = dest
                ts[length] = mul(gs[g],ts[i])
                ti[length] = mul(ti[i],gi[g])
                length += 1
    assert length==n

    # Deterministic Schreier generators. Recompute the stabilizer closure
    # only when a generator outside the current closure is encountered.
    small = []
    subgroup = {I.tobytes()}
    for j,g in enumerate(gs):
        for start in range(0,n,512):
            sl = slice(start,min(n,start+512))
            dest = pos[pp[j,tq[sl]]]
            assert np.all(dest>=0)
            hs = norm(mul(ti[dest],mul(g,ts[sl])))
            for h in hs:
                if h.tobytes() not in subgroup:
                    small.append(h.copy())
                    subgroup = generated(small,limit)
    print(tag,"orbit",n,"stabilizer",len(subgroup),"projective group order",
          n*len(subgroup),"stabilizer generators",len(small),flush=True)

    def contains(g):
        dest = idx[int(mul(g,pts[base,:,None])[:,0] @ weights)]
        j = pos[dest]
        return j>=0 and norm(mul(ti[j],g)).tobytes() in subgroup
    assert all(contains(g) for g in gs)
    return contains

models = [model(r,f"extension {i}") for i,r in enumerate(R)]
# The semilinear field involution of the seed: z -> z^-1, omega -> omega^2.
B = np.column_stack([power(U,(-j)%19)[:,0] for j in range(9)])
assert ident(mul(B,bar[B]))
twist = lambda g: mul(B,mul(bar[g],bar[B]))
assert ident(mul(twist(U),U)) and ident(mul(twist(S),S))
for i,contains in enumerate(models):
    print("extension",i,"contains [r0,r1]:",[bool(contains(r)) for r in R],
          "contains their semilinear twists:",[bool(contains(twist(r))) for r in R])
```
