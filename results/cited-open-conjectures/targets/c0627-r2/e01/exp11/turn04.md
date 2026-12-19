```python
from itertools import product
from math import gcd
from collections import Counter
import numpy as np

def survey(p):
    caps = (p-1, (p-1)//2, (p-1)//2)
    D, stride = 4*p, 4*p+1
    units = [z for z in range(p) if gcd(z,p)==1]
    cols = list(product(range(p), repeat=2))
    frames = [(L,R) for L,R in product(cols,repeat=2)
              if gcd(L[0]*R[1]-L[1]*R[0],p)==1]
    triples = [(x+2*h,y+h,x+y+h) for x,y,h in
               product(*(range(v+1) for v in caps))]
    # A two-site path starts at residue 0. Normalize its outer L by a
    # unit. For fixed L every admissible R is u*R0+t*L: t*L contributes
    # zero at this boundary, and u can be absorbed at the next site.
    outer = {}
    second = []
    for L,R in frames:
        rows = [0]*p
        zero = set()
        for X,Y,d in triples:
            a = -(L[0]*X+L[1]*Y)%p
            b = (R[0]*X+R[1]*Y)%p
            rows[a] |= 1 << (stride*b+d)
            if a==0:
                zero.add((b,d))
        second.append(rows)
        if L not in outer and L==min(tuple(u*j%p for j in L) for u in units):
            outer[L] = (R,zero)

    profiles, examples = [], {}
    for L,(R,z) in outer.items():
        for f,rows in zip(frames,second):
            s = 0
            for b,d in z:
                s |= rows[b] << d
            profiles.append(s)
            examples.setdefault(s, ((L,R),f))
    mult = Counter(profiles)
    n = len(profiles)
    print("p,caps,frames,outer types,normalized pairs,distinct profiles:",
          p,caps,len(frames),len(outer),n,len(mult),flush=True)

    # Reversing the other two sites and replacing (L,R) by (-R,-L)
    # gives another arbitrary normalized prefix with the SAME junction
    # residue. Match its degree D-d to the forward prefix degree d.
    nbits = p*stride
    data = b''.join(s.to_bytes((nbits+7)//8,'little') for s in profiles)
    arr = np.frombuffer(data,dtype=np.uint8).reshape(n,-1)
    bits = np.unpackbits(arr,axis=1,bitorder='little')[:,:nbits]
    inv = [int.from_bytes(row.tobytes(),'little') for row in
           np.packbits(bits.T,axis=1,bitorder='little')]
    full = (1<<n)-1
    for name,predicate in [
        ("junction zero only",lambda b,d:b==0),
        ("both pairs degree 2p only",lambda b,d:d==2*p),
        ("unrestricted junction and degrees",lambda b,d:True)]:
        keys = [(b*stride+d,inv[b*stride+D-d]) for b in range(p)
                for d in range(D+1) if predicate(b,d)]
        keys.sort(key=lambda t:t[1].bit_count(),reverse=True)
        keys = [(1<<i,full^ix) for i,ix in keys if ix]
        fails = 0
        first = None
        for s,mul in mult.items():
            left = full
            for bit,absent in keys:
                if s&bit:
                    left &= absent
                    if not left:
                        break
            if left:
                fails += mul*left.bit_count()
                if first is None:
                    j = (left&-left).bit_length()-1
                    first = (examples[s], examples[profiles[j]])
        print(name, "failing ordered normalized pair-pairs:",fails,"of",n*n,
              "first (forward and reversed-negated prefixes):",first,flush=True)

survey(3)
survey(9)
```
