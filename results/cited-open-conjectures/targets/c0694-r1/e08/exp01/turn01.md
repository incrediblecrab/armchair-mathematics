```python
import itertools as it
import tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="pinned_shell16_"))
src = r'''
import itertools as it
from pathlib import Path
import numpy as np

U = np.uint64
I = U(0xfedcba9876543210)
LO = U(0x1111111111111111)
TYPES = [(4,), (3,2), (2,2,2), (5,), (4,2), (3,3), (3,2,2), (2,2,2,2)]

def perm(*cycles):
    p = list(range(16))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return U(sum(v << (4*i) for i,v in enumerate(p)))

PINS = [perm((0,1,2,3,4)), perm((0,1,2,3),(4,5))]

def right(x,q):
    # At position i, the new image is q[x[i]].
    q = int(q)
    lut = np.array([((q >> (4*(i&15))) & 15) |
                    (((q >> (4*(i>>4))) & 15) << 4) for i in range(256)], np.uint8)
    a = np.ascontiguousarray(x,dtype='<u8')
    return lut[a.view(np.uint8)].view('<u8').reshape(a.shape)

def inv(q):
    q = int(q)
    return U(sum(i << (4*((q >> (4*i)) & 15)) for i in range(16)))

def swap(x,i,j):
    d = ((x >> U(4*i)) ^ (x >> U(4*j))) & U(15)
    return x ^ (d << U(4*i)) ^ (d << U(4*j))

def pin_allowed(x,q):
    u = x ^ q
    v = (u | (u>>U(1)) | (u>>U(2)) | (u>>U(3))) & LO
    for _ in range(4):
        v &= v-U(1)
    return (u==0) | (v!=0)

def keys(t):
    m = sum(t)
    S = np.array(list(it.combinations(range(16),m)),dtype=U)
    templates = set()
    for seq in it.permutations(range(m)):
        p = list(range(m))
        k = 0
        for l in t:
            c = seq[k:k+l]
            for i,j in zip(c,c[1:]+c[:1]):
                p[i] = j
            k += l
        templates.add(tuple(p))
    out = np.empty((len(templates),len(S)),dtype=U)
    for k,p in enumerate(sorted(templates)):
        out[k] = I ^ np.bitwise_xor.reduce((S ^ S[:,p]) << (U(4)*S),axis=1)
    return out.ravel()

def loc(sorted_keys,x):
    i = np.searchsorted(sorted_keys,x)
    ok = i < len(sorted_keys)
    ok &= sorted_keys[np.minimum(i,len(sorted_keys)-1)] == x
    return np.where(ok,i,-1).astype(np.int32)

def load(name):
    return np.load(Path(__file__).parent/(name+'.npy'),mmap_mode='r')
'''
(work/"shell.py").write_text(src)
ns = {"__file__": str(work/"shell.py")}
exec(src,ns)
U,I,TYPES,PINS,keys,right,inv,pin_allowed,loc = [
    ns[k] for k in ("U","I","TYPES","PINS","keys","right","inv","pin_allowed","loc")]
print("workspace",work,flush=True)

for name,types in [('row',TYPES[:3]),('cen',TYPES[3:])]:
    blocks = [keys(t) for t in types]
    labels = np.repeat(np.arange(len(types),dtype=np.uint8),[len(b) for b in blocks])
    k = np.concatenate(blocks)
    del blocks
    order = np.argsort(k)
    k,labels = k[order],labels[order]
    del order
    assert np.all(k[1:]>k[:-1])
    np.save(work/(name+'.npy'),k)
    np.save(work/(name+'type.npy'),labels)
    print(name, list(zip(types,np.bincount(labels).tolist())),flush=True)
    for b,q in enumerate(PINS):
        assert right(right(k[:500],q),inv(q)).tolist()==k[:500].tolist()
        # At root q the column with relative key s is the actual permutation s*q.
        shared = np.empty(len(k),np.int32)
        for start in range(0,len(k),131072):
            sl = slice(start,min(start+131072,len(k)))
            shared[sl] = loc(k,right(k[sl],q))
        np.save(work/(f'{name}share{b}.npy'),shared)
        h = shared>=0
        M = np.bincount(len(types)*labels[h].astype(np.int32)+labels[shared[h]],
                        minlength=len(types)**2).reshape(len(types),len(types))
        print("branch",b,"shared",name,"root-q type x identity-root type",M.tolist(),flush=True)
        if name=='cen':
            for r,other in enumerate([q,inv(q)]):
                eligible = pin_allowed(k,other)
                np.save(work/(f'allow{b}{r}.npy'),eligible)
                print("branch",b,"root",r,"blocked by other pin, by type",
                      np.bincount(labels[~eligible],minlength=len(types)).tolist(),flush=True)
        del shared,h
    del k,labels
```
