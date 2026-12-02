```python
from functools import cache
from itertools import groupby

@cache
def weights(r):
    full = (1 << (r-1))-1
    w = [[0]*((r+1)//2) for _ in range(full+1)]
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        a = full ^ s
        t = a
        while True:
            w[t][s.bit_count()] += (-1)**((a^t).bit_count())
            if not t:
                break
            t = (t-1)&a
    return tuple(tuple((k,v) for k,v in enumerate(row) if v) for row in w)

def gaussian(n,q):
    b = [[1]]
    for j in range(1,n+1):
        a = b[-1]
        b.append([1]+[a[t-1]+q**t*a[t] for t in range(1,j)]+[1])
    return b

def columns(n,r,B):
    W = weights(r)
    A = [[0]*((r+1)//2) for _ in range(r)]
    tail = [1]*len(W)
    for mask,w in enumerate(W):
        bit = mask & -mask
        t = bit.bit_length()
        rest = mask ^ bit
        if rest:
            u = (rest & -rest).bit_length()
            tail[mask] = B[n-t][u-t]*tail[rest]
        for k,v in w:
            A[t][k] += v*tail[mask]
    return A

def horner(p,x):
    z = 0
    for v in p:
        z = z*x+v
    return z

# Without knowing G: let k be its degeneracy. A k-core on v vertices
# contributes at least kv/2 edges; joining the rest costs at least n-v.
# Thus for k>=2, e>=n-1+k(k-1)/2>=3k when n>=7. For k=1, e>=6.
# In a degeneracy ordering <=1+h*k field values are forbidden per vertex.
# The fractions b_i=(1+h*d_i)/q have sum m/q<1 and max <=1/3.
# Concavity gives product(1-b_i)>=(2/3)^3. This bounds N_1.
# For t>=2 use the union bound on t-spaces in the deleted hyperplanes.
# All bounds below are for the simultaneous box, not sampled graphs.
for n in range(7,13):
    for r in (7,9,11):
        if r>n:
            continue
        d = (r-1)//2
        keep = dict.fromkeys(range(1,145))
        for q in list(range(2*n,65))+[81,128,257,1024,10**5]:
            B = gaussian(n,q)
            lo = [1,(8*q**n+27*(q-1)-1)//(27*(q-1))]
            hi = [1,B[n][1]]
            for t in range(2,r):
                hi.append(B[n][t])
                lo.append(B[n][t]-(q-1)*B[n-1][t])
            A = [[v*(16*q)**i for i,v in enumerate(row)] for row in columns(n,r,B)]
            for a,old in list(keep.items()):
                c = [horner(row,-a) for row in A]
                low = sum(v*(l if v>=0 else u) for v,l,u in zip(c,lo,hi))
                high = sum(v*(u if v>=0 else l) for v,l,u in zip(c,lo,hi))
                s = 1 if low>0 else -1 if high<0 else 0
                if s and old in (None,s):
                    keep[a] = s
                else:
                    del keep[a]
        runs = []
        for s,g in groupby(range(1,145),key=keep.get):
            a = list(g)
            if s:
                runs.append((a[0],a[-1],s))
        print("n,r",n,r,"box-unanimous signs at -a/(16q):",runs,flush=True)
```
