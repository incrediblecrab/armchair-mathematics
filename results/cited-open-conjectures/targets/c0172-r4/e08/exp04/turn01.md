```python
import os, tempfile, itertools, sys
work = tempfile.mkdtemp(prefix="wheelstrip_")
src = r'''
import itertools
from functools import lru_cache, reduce
from operator import matmul
import numpy as np
from scipy.sparse import csr_matrix

# Sector vertices: 0=hub, 1,2=left x,y, 3,4=right x,y.
def faces(l,r,d):
    f = [(0,1,3)]
    if l and r:
        f += [(1,3,4),(1,4,2)] if d==0 else [(1,3,2),(2,3,4)]
    elif l: f += [(1,2,3)]
    elif r: f += [(1,3,4)]
    return f

def sectors(l,r):
    return [(l,r,d,m) for d in range(1+int(l and r))
            for m in range(1 << len(faces(l,r,d)))]

def words(h):
    return itertools.product(*(sectors(l,r) for l,r in zip(h,h[1:]+h[:1])))

@lru_cache(None)
def transfer(L,R,pal):
    a,b,d,m = L
    bb,c,e,n = R
    assert b==bb
    A,B,C = (4**(1+h) for h in (a,b,c))
    i,j,k = np.ogrid[:A,:B,:C]
    col = [0,i%4,i//4,j%4,j//4,k%4,k//4]
    lf = faces(a,b,d)
    rf = [tuple(t+2 if t else 0 for t in f) for f in faces(b,c,e)]
    marksL = [f for z,f in enumerate(lf) if m>>z&1]
    marksR = [f for z,f in enumerate(rf) if n>>z&1]
    good = np.ones((A,B,C),dtype=bool)
    good &= ((1 << col[3]) & pal) != 0
    for f in marksR:
        for u,v in itertools.combinations(f,2):
            good &= col[u] != col[v]
    for v in range(3,4+b):
        if any(v in f for f in marksL+marksR): continue
        nbr = set().union(*(set(f)-{v} for f in lf+rf if v in f))
        seen = reduce(np.bitwise_or,(1 << col[u] for u in nbr))
        good &= np.array([s.bit_count() >= min(3,len(nbr)) for s in range(16)])[seen]
    I,J,K = good.nonzero()
    return csr_matrix((np.ones(len(I),dtype=np.int64),(I*B+J,J*C+K)),
                      shape=(A*B,B*C))

def diag_counts(w,upto):
    # At repetition k the trace counts extendable core maps, not choices of
    # stellation-center colors. These bounds ensure the returned counts fit.
    assert sum(1+s[0] for s in w)*upto <= 30
    t = min(range(len(w)),key=lambda i:w[i-1][0]+w[i][0])
    w = w[t:]+w[:t]
    # Subset inversion for the union of x colors; masks with equal weights
    # under permutations fixing color 0 are grouped together.
    weights = [(15,1)] if any(s[3]&1 for s in w) else [(15,1),(3,-3),(6,-3),(1,2),(2,6)]
    result = []
    # Color symmetry applies to the trace, NOT to individual diagonal
    # entries. Use every labeled palette to get exact per-state counts.
    if len(weights)>1:
        weights = [(15,1)] + [(s,-1) for s in range(16) if s.bit_count()==2] + [
            (s,2) for s in (1,2,4,8)]
    for pal,coef in weights:
        P = reduce(matmul,(transfer(w[i-1],s,pal) for i,s in enumerate(w))).toarray()
        Q = P
        if not result: result = [np.zeros(P.shape[0],np.int64) for _ in range(upto)]
        for j in range(upto):
            result[j] += coef*Q.diagonal()
            if j+1<upto: Q = Q@P
    assert all((v>=0).all() for v in result)
    return result

def direct(w):
    # Independent exhaustive enumeration using actual cyclic vertex IDs,
    # open neighborhoods, and the missing-fourth-color extension.
    n=len(w)
    assert n>=3
    x=list(range(1,1+n)); y={i:n+1+j for j,i in enumerate(i for i,s in enumerate(w) if s[0])}
    N=1+n+len(y)
    adj=[set() for _ in range(N)]
    mark=[]
    for i,(l,r,d,m) in enumerate(w):
        j=(i+1)%n
        labels=[0,x[i],y.get(i),x[j],y.get(j)]
        for z,f in enumerate(faces(l,r,d)):
            tri=tuple(labels[v] for v in f)
            for u,v in itertools.combinations(tri,2):
                adj[u].add(v); adj[v].add(u)
            if m>>z&1:
                v=len(adj); adj.append(set(tri))
                for u in tri: adj[u].add(v)
                mark.append(tri)
    ans=0
    for c in itertools.product(range(4),repeat=N-1):
        col=[0,*c]
        if any(len({col[u] for u in f})!=3 for f in mark): continue
        col.extend(6-sum(col[u] for u in f) for f in mark)
        ans+=all(len({col[u] for u in a})>=min(3,len(a)) for a in adj)
    return ans
'''
with open(os.path.join(work,"strip.py"),"x") as f:
    f.write(src)
sys.path.insert(0,work)
from strip import *
print("module:",work,flush=True)
short=(0,0,0,0)
wheel=int(diag_counts((short,)*10,1)[0].sum())
print("10-cycle wheel, pinned:",wheel,flush=True)
assert wheel==900

for h in ((0,1),(0,0,1),(0,1,1)):
    first=2 if len(h)==2 else 1
    upto=6
    minima=[None]*(upto-first+1)
    nwords=common=0
    for w in words(h):
        ds=diag_counts(w,upto)
        totals=[int(v.sum()) for v in ds]
        if nwords in (0,5,11):
            assert direct(w*first)==totals[first-1]
        for j in range(first,upto+1):
            item=(totals[j-1],tuple((s[2],s[3]) for s in w))
            i=j-first
            if minima[i] is None or item<minima[i]: minima[i]=item
            if item[0]==0:
                print("ZERO: heights, sectors (l,r,d,m), repetitions:",h,w,j,flush=True)
                raise SystemExit
        # A common boundary state with accepted walks of lengths 2 and 3
        # gives all lengths >=2 by concatenation; length 1 alone suffices.
        if (ds[0]>0).any() or ((ds[1]>0)&(ds[2]>0)).any(): common+=1
        nwords+=1
    print("heights",h,"sector words",nwords,"k",list(range(first,upto+1)),
          "min pinned core counts",[v[0] for v in minima],
          "first minimizer (diagonal,face-mask)",minima[0][1],
          "all-repetitions certificates",common,flush=True)
```
