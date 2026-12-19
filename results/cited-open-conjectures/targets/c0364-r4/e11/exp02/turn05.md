```python
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from collections import Counter

# d=2, transpose D/B. P is now the two-letter endpoint (q+1,q)
# and Q=(q,q,1); the doubled test duplicates every row vertically.
# Delete the unique largest letter by GL branching. The endpoint Q
# and mixed L are each a sum over corners minus a correction depending
# only on the free row lengths f (the columns not in two-row overlaps).
# Determine the correction and *individual* corner terms, not just L.

def parts(n,k,m):
    if k==1:
        if n<=m:
            yield (n,)
    else:
        for i in range(min(n,m), (n+k-1)//k-1, -1):
            for r in parts(n-i,k-1,i):
                yield (i,)+r

@lru_cache(None)
def lr(A,B,C):
    if any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    edges=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    word=[0]*len(cells); used=[0]*len(B)
    def fill(k):
        if k==len(cells):
            return 1
        up,rt,row=edges[k]
        ways=0
        for j in range(word[up]+1 if up>=0 else 0,(word[rt] if rt>=0 else row)+1):
            if used[j]>=B[j] or (j and used[j]>=used[j-1]):
                continue
            word[k]=j;used[j]+=1
            ways+=fill(k+1)
            used[j]-=1
        return ways
    return fill(0)

@lru_cache(None)
def tensor(factors,C):
    if not factors:
        return int(not any(C))
    if len(factors)==1:
        return int(factors[0]==C)
    if len(factors)==2:
        return lr(*factors,C)
    b=factors[-1]
    return sum(lr(a,b,C)*tensor(factors[:-1],a)
               for a in parts(sum(C)-sum(b),len(C),C[0])
               if all(x<=y for x,y in zip(a,C)) and lr(a,b,C))
def coeff(factors,C):
    return tensor(tuple(sorted((r for r in factors if any(r)),key=lambda r:(sum(r),r))),C)

@lru_cache(None)
def spin(f,k):
    if not f:
        return int(k==0)
    return sum(spin(f[:-1],j) for j in range(abs(k-f[-1]),k+f[-1]+1,2))

def inspect(f):
    S=sum(f);t=(S-1)//2
    P=spin(f,1)
    if P not in (1,2):
        return
    R=[(x,x,0,0) for x in f]
    corr1=coeff(R,(t+2,t,t,t))
    corr2=coeff(R,(t+1,t+1,t,t))
    stat[P,'correction',corr1,corr2]+=1
    for j in range(len(f)):
        if j and f[j]==f[j-1]:
            continue
        x=f[j]
        for s in (-1,1):
            if x+s<0:
                continue
            fv=list(f);fv[j]+=s
            base=spin(tuple(fv),0)
            G=R[:]
            G[j]=(x,x-1,0,0) if s<0 else (x+1,x+1,1,0)
            tt=t+int(s>0)
            val=coeff(G,(tt+1,tt,tt,tt))
            # Inspect dependence on proximity to the largest side.
            key=(P,'corner',s,('zero' if not x else
                   'dominant' if 2*x>=S else 'positive'),base,val)
            stat[key]+=1
            if key not in ex:
                ex[key]=f,j
stat=Counter();ex={}
for n in range(1,7):
    for pos in combinations_with_replacement(range(1,11),n):
        if sum(pos)%2==1 and sum(pos)<=23:
            inspect((0,)+pos)
for k,v in sorted(stat.items()):
    print(k,v,'example',ex.get(k,''))
```

