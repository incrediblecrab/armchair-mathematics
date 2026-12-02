```python
from itertools import permutations, islice
from collections import Counter
from time import monotonic
import numpy as np

# Finish the first profile's exceptional orbit, using only its 3-cube.
cube = (0, 1, 2, 4, 3, 5, 6, 7)
pending = set(permutations(range(8), 3))
covered = Counter()
for m in (8, 16):
    h = 7*m//8
    g = np.indices((h+1,)*4, dtype=np.int16).reshape(4, -1)
    b = [(-sum(g[j] for j,v in enumerate(cube[4:]) if (v>>i)&1)) % m
         for i in range(3)]
    o = 5*m - g.sum(axis=0) - sum(b)
    rows = np.column_stack((o, *b, *g))
    rows = rows[(rows.min(axis=1)>=0) & (rows.max(axis=1)<=h)]
    for i,j,k in sorted(pending):
        ok = (rows[:,i]<=m//2) & (rows[:,j]<=3*m//4) & (rows[:,k]<=13*m//16)
        if ok.any():
            r = rows[ok.argmax()]
            assert sum(r)==5*m and all(sum(x for v,x in zip(cube,r) if v>>a&1)%m==0 for a in range(3))
            pending.remove((i,j,k))
            covered[m] += 1
    if not pending:
        break
print("Exceptional first profile: covered ordered rankings",dict(covered),"missing",sorted(pending),flush=True)

# For singleton supports, batch the low/high digit computations. Try a
# heavy-only q=4 witness first: it scales to every higher exponent.
start = monotonic()
pool = sorted(set(range(32))-{1,2,4,8,16}, reverse=True)
maps = [tuple(sum(((v>>i)&1)<<p[i] for i in range(5)) for v in range(32))
        for p in permutations(range(5))]
images = np.array([[1<<p[v] for p in maps] for v in range(32)], dtype=np.uint32)
def reps(pre, start_ix, ims, ident, parity):
    if len(pre)==10:
        yield pre, 120//int(np.count_nonzero(ims==ident)), parity
        return
    for ix in range(start_ix,len(pool)-9+len(pre)):
        v=pool[ix]
        ni=ident|(1<<v)
        a=ims|images[v]
        if int(a.max())==ni:
            yield from reps(pre+(v,),ix+1,a,ni,parity^v)

P=0x11111
pack=np.array([sum(((v>>i)&1)<<(4*i) for i in range(5)) for v in range(32)],np.int32)
compact=np.zeros(P+1,np.uint8)
compact[pack]=np.arange(32)
sizes=np.array([e.bit_count() for e in range(1024)],np.intp)
pop=sizes[:32]
def classify(H):
    n=len(H)
    t=np.zeros((n,1024),np.int32)
    for i in range(10):
        s=1<<i
        t[:,s:2*s]=t[:,:s]+pack[H[:,i,None]]
    par=compact[t&P]
    q2=(sizes+pop[par]==10)
    have=np.zeros((n,11,32),bool)
    have[np.arange(n)[:,None],sizes,par]=True
    rr,cc=np.nonzero((par==0)&(sizes%2==0))
    match=have[rr,(20-sizes[cc])//2,compact[(t[rr,cc]>>1)&P]]
    q4=np.zeros(n,bool)
    q4[rr[match]]=True
    ans=np.where(q4,1,0)  # 1: q4 heavy only; 2: q2 self-loop
    for i in np.flatnonzero(~q4):
        # If E plus its forced J has sum 2*sum(F), |F|=5,
        # take E once, J once and F another q-2 times.
        z=t[i,q2[i]]
        if np.isin((z+(z&P))//2,t[i,sizes==5]).any():
            ans[i]=2
    ans[~q2.any(axis=1)]=-1
    return ans

it=reps((),0,np.zeros(120,np.uint32),0,0)
stats,weights=Counter(),Counter()
all_orbits=all_labeled=0
hard=[]
complete=False
while True:
    batch=list(islice(it,128))
    if not batch:
        complete=True
        break
    all_orbits+=len(batch)
    all_labeled+=sum(z[1] for z in batch)
    odd=[z for z in batch if z[2]]
    if odd:
        ans=classify(np.array([z[0] for z in odd],np.intp))
        for (H,w,_),code in zip(odd,ans.tolist()):
            stats[code]+=1
            weights[code]+=w
            if code<=0 and len(hard)<80:
                hard.append((H,w,code))
    if monotonic()-start>55:
        break
print("Singleton complete:",complete,"all orbits/labeled:",all_orbits,all_labeled,
      "last canonical support:",batch[-1][0] if batch else None)
print("Odd-incidence categories (1=q2 direct and q4 scalable, 2=q2 self-loop, 0=unresolved, -1=q2 failure)")
print("orbit counts:",dict(stats),"labeled counts:",dict(weights))
print("Unresolved representatives and weights:",hard)
```
