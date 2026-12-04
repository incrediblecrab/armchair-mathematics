```python
import itertools as it
import time
from collections import Counter
import numpy as np

P = np.array([[(s >> i) & 1 for i in range(4)] for s in range(16)], dtype=np.int16)
V = np.array([x for x in it.product(range(11), repeat=4)
              if sum(x) == 10 and all((v-x[0]) % 2 == 0 for v in x)], dtype=np.int16)
assert len(V) == 76
A = P @ V.T
need = (A[:, None, :, None] + A[None, :, None, :] - 10).reshape(256, -1)
ids = [16*i+k for i in range(1,16) for k in range(1,16) if (i,k) != (15,15)]
ids.sort(key=lambda t: (min((t//16).bit_count(), (t%16).bit_count()),
                        -max((t//16).bit_count(), (t%16).bit_count())))
ids = np.array(ids)
need = need[ids]
bits = [[int.from_bytes(np.packbits(row <= b, bitorder='little').tobytes(), 'little')
         for b in range(11)] for row in need]
full = (1 << 5776)-1

def mask(caps):
    out = full
    for masks, b in zip(bits, caps.tolist()):
        if b < 10:
            out &= masks[b]
            if not out:
                break
    return out

def rect(M):
    return (P @ M @ P.T).ravel()[ids]

cell = np.array([rect(np.eye(16, dtype=np.int16)[s].reshape(4,4)) for s in range(16)])
perms = list(it.permutations(range(4)))
cmaps = [[sum(((s>>p[j])&1)<<j for j in range(4)) for s in range(16)] for p in perms]

def orbit(n):
    rows = [(n>>(4*i))&15 for i in range(4)]
    cols = [sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(4)]
    ret=set()
    for w in (rows, cols):
        for cm in cmaps:
            a = [cm[t] for t in w]
            ret.update(a[i]|(a[j]<<4)|(a[k]<<8)|(a[l]<<12) for i,j,k,l in perms)
    return ret

seen=set()
graphs=[]
for n in range(65536):
    if n not in seen:
        orb=orbit(n)
        seen.update(orb)
        graphs.append((n,len(orb)))
assert sum(x[1] for x in graphs)==65536

def prove(d, T, seconds):
    # Every integer table with entries <= 2d-1 and total T is covered.
    # A leaf is certified by a single margin pair valid throughout that box.
    start=time.monotonic()
    capmax=2*d-1
    initial=Counter()
    residual=[]
    for n,osize in graphs:
        l=np.array([d*((n>>i)&1) for i in range(16)],dtype=np.int16)
        u=l+d-1
        s=int(u.sum())-T
        left=T-int(l.sum())
        if min(s,left)<0: continue
        a,b=l@cell,u@cell
        if mask(np.maximum(a,b-s)//d):
            initial['common']+=1
        else:
            residual.append((n,osize,l,u,a,b,s,left))
    residual.sort(key=lambda x:(-x[0].bit_count(),x[0]))
    print("scale",d,"total",T,"initially solved",initial['common'],
          "to subdivide",len(residual),flush=True)
    total=0; solved=[]; pending=[]; bad=None
    for n,osize,l,u,a,b,s,left in residual:
        if time.monotonic()-start>=seconds:
            pending.append(n)
            continue
        stack=[(l,u,a,b,s,left)]
        nodes=0
        while stack and nodes<80000 and time.monotonic()-start<seconds:
            l,u,a,b,s,left=stack.pop(); nodes+=1
            if min(s,left)<0: continue
            cap=np.maximum(a,b-s)//d
            z=mask(cap)
            if z: continue
            if s==0 or left==0:
                M=(u if s==0 else l).reshape(4,4)
                assert M.sum()==T and not mask(rect(M)//d)
                bad=M.tolist(); break
            # Effective range of each rectangle, using both the box and total.
            upper=np.minimum(b,a+left)//d
            active=(upper>cap) & (cap<10)
            weights=cell @ active.astype(np.int16)
            widths=u-l
            k=int(np.argmax((weights+1)*widths))
            assert widths[k]>0
            mid=(int(u[k])+int(l[k]))//2
            dl=mid+1-int(l[k]); du=int(u[k])-mid
            l2=l.copy(); l2[k]=mid+1
            u2=u.copy(); u2[k]=mid
            if left>=dl: stack.append((l2,u,a+dl*cell[k],b,s,left-dl))
            if s>=du: stack.append((l,u2,a,b-du*cell[k],s-du,left))
        total+=nodes
        if bad is not None: break
        if stack: pending.append(n)
        else: solved.append((n,nodes))
    print("scale",d,"nodes",total,"solved by subdivision",len(solved),
          "hardest solved",max(solved,key=lambda x:x[1],default=None),
          "remaining",[hex(n) for n in pending],"bad",bad,flush=True)
    return not pending and bad is None, bad

# If h>=16, B_ij=floor(16 M_ij/h) <=31, and
# sum B >= 16(20-6/h)-16(1-16/h) = 304+160/h > 304.
# For h=8, B=2M has total 308. Reduce B entrywise to total 305.
# A margin pair at scale 16 satisfying the cuts for B then satisfies
# the unrounded cuts for M at scale h, even when h=8.
ok,bad=prove(16,305,155)
if not ok:
    # Independent fall-back: exact instance q=16, h=8, T=154.
    prove(8,154,95)
```
