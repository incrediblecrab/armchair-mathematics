```python
from itertools import combinations, product
import numpy as np

def test(k):
    M = 2*k + 1
    # T[x,y,a,b,c,d]: an actual assignment of four k-sets of [M]
    # with these overlaps in pair order 01,23,02,03,12,13.
    T = np.zeros((k+1,)*6, dtype=bool)
    D = np.array([sum(1 << i for i in S)
                  for S in combinations(range(M),k)], dtype=np.int32)
    pc = np.array([i.bit_count() for i in range(1 << M)], dtype=np.int16)
    for x in range(k+1):
        sizes = (x,k-x,k-x,1+x)  # AB, A only, B only, neither
        starts = (0,x,k,2*k-x)
        cells = [((1 << h)-1) << p for h,p in zip(sizes,starts)]
        A, B = cells[0]|cells[1], cells[0]|cells[2]
        ad, bd = pc[A&D], pc[B&D]
        for n in product(*(range(h+1) for h in sizes)):
            if sum(n) != k:
                continue
            C = sum(((1 << h)-1) << p for h,p in zip(n,starts))
            T[x,pc[C&D],n[0]+n[1],ad,n[0]+n[2],bd] = True
    types = int(T.sum())
    # Turn each cross-overlap axis into a path-length axis, using
    # prefix/suffix Boolean OR. No relaxation or floating point.
    for ax in range(2,6):
        V = np.moveaxis(T,ax,0)
        le = np.logical_or.accumulate(V,axis=0)
        ge = np.logical_or.accumulate(V[::-1],axis=0)[::-1]
        T = np.moveaxis(np.stack([le[L//2] if L%2 else ge[k-L//2]
                                  for L in range(1,M+1)]),0,ax)
    shape = (M,)*4
    u,v,w,z = np.ogrid[tuple(slice(1,M+1) for _ in range(4))]
    quad = u+v+w+z
    totals = [0,0,0,0]
    examples = []
    for E in range(2,2*k+1,2):
        for O in range(1,M+1,2):
            # E=2k and O=M are saturation sentinels.
            if E<2*k and O<M and E+O<M+2:
                continue
            lo,hi = k-E//2,O//2
            possible = T[lo:hi+1].any(axis=0)
            legal = (quad%2==0)|(quad>=M+2)
            for s in (u+w,v+z):
                legal = legal & (s+np.where(s%2==0,O,E)>=M+2)
            e,o = np.full(shape,2*k),np.full(shape,M)
            # Add the four cross paths first; the outgoing fibre path
            # then just intersects the resulting overlap interval.
            for s in (u+v,w+z,u+E+z,u+O+z,v+E+w,v+O+w):
                e = np.minimum(e,np.where(s%2==0,s,2*k))
                o = np.minimum(o,np.where(s%2==1,s,M))
            totals[0] += 1
            totals[1] += int(legal.sum())
            for y in range(k+1):
                wanted = legal & (y>=k-e//2) & (y<=o//2)
                missing = wanted & ~possible[y]
                totals[2] += int(wanted.sum())
                totals[3] += int(missing.sum())
                assert not np.any(legal & possible[y] & ~wanted)
                if missing.any() and len(examples)<3:
                    ix = tuple(np.argwhere(missing)[0])
                    examples.append((E,O,tuple(int(i+1) for i in ix),y,
                                     [t for t in range(k+1) if possible[(t,)+ix]]))
    print("k, exact four-set overlap types, input profiles, legal cross tiles,"
          " permitted integer output overlaps, unwitnessed:",
          k,types,*totals,flush=True)
    if examples:
        print("Examples (E,O,cross lengths,target,attained):",examples,flush=True)

for k in range(2,8):
    test(k)
```
