```python
import numpy as np
from itertools import product

# Pin a word F in one row. The remaining constraints all have the form
# "not (i in T_d(U) and i+v in T_d(V))".
# For F in H use U=H,V=S. For F in S use U=H,V_i=H_{-i}.
def transfer(f, pin, weights, limit=120):
    offsets = [(d, j if pin == 'H' else -j-d)
               for d in (1,2) for j in range(len(f)-d)
               if f[j] == f[j+d] == '1']
    if not offsets:
        return None
    top = max(v for d,v in offsets)
    mem = max(2, max(top-v+d for d,v in offsets))
    mask = (1 << mem)-1
    vs = [v for v in range(mask+1) if not v & (v>>1) & (v>>2)]
    ids = {(u,v):n for n,(u,v) in enumerate(product(range(3),vs))}
    # u encodes the two recent U-bits; 11 is also legal.
    ids = {(u,v):n for n,(u,v) in enumerate(product(range(4),vs))}
    edges = [([],[]) for _ in range(4)]
    for (u,v),src in ids.items():
        for a,b in product(range(2),repeat=2):
            x,y = 2*u+a,2*v+b
            if (x&7)==7 or (y&7)==7:
                continue
            if any((x&1) and (x & (1<<d)) and
                   (y & (1<<(top-t))) and (y & (1<<(top-t+d)))
                   for d,t in offsets):
                continue
            p,q = edges[2*a+b]
            p.append(src)
            q.append(ids[x&3,y&mask])
    P = np.concatenate([np.array(p,dtype=np.int32) for p,q in edges])
    Q = np.concatenate([np.array(q,dtype=np.int32) for p,q in edges])
    wu,wv,c = weights
    C = np.concatenate([np.full(len(p),wu*(k//2)+wv*(k%2)-c,np.int32)
                        for k,(p,q) in enumerate(edges)])
    z = np.zeros(len(ids),np.int32)
    for it in range(1,limit+1):
        zz=z.copy()
        np.maximum.at(zz,Q,z[P]+C)
        if np.array_equal(zz,z):
            assert (z[Q]>=z[P]+C).all()
            return ('cert',it,int(z.max()))
        z=zz
    return ('open',int(z.max()))

for f in ['11011011','1101011','110011','1101101011','110110011',
          '1101011011','110101011','101010101','110110101011',
          '1101101101011','110110011011','110101101011','1101101011011']:
    print(f,transfer(f,'H',(16,8,15)),transfer(f,'S',(4,4,5)),flush=True)
```
