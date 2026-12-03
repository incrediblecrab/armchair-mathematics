```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np

# Turn 6 bounded the generated modulus of every zero-dimensional
# two-sum stratum by 48, including the templates with full cycles.
# Test the whole finite superset rather than just those strata.
def partitions(n, k, lo=1):
    if k == 0:
        if n == 0:
            yield ()
        return
    for i in range(lo, n//k + 1):
        for p in partitions(n-i, k-1, i):
            yield (i,) + p

I, J = np.array(list(combinations(range(9), 2))).T

def finite_shapes(n):
    shapes = set()
    for s in range(1, n):
        if n % s or n//s < 3:
            continue
        o = n//s
        # r_s=6 leaves exactly three path components, counting isolated
        # sites. Every other component is a full cycle of order o.
        for cycles in range(6//o + 1):
            for lengths in partitions(9-cycles*o, 3):
                if max(lengths) >= o:
                    continue
                other_cycles = range(1, s) if cycles == 2 else (0,)
                if not cycles:
                    starts = np.indices((1,n,n), dtype=np.int16).reshape(3,-1).T
                else:
                    # Fix a full cycle at 0. Translation by a multiple of
                    # s preserves it and puts the first path start in [0,s).
                    starts = np.indices((s,n,n), dtype=np.int16).reshape(3,-1).T
                if lengths[1] == lengths[2]:
                    starts = starts[starts[:,1] < starts[:,2]]
                for r in other_cycles:
                    fixed = (() if not cycles else tuple(range(0,n,s)))
                    if cycles == 2:
                        fixed += tuple(range(r,n,s))
                    for lo in range(0,len(starts),4096):
                        T = starts[lo:lo+4096]
                        cols = [np.full(len(T), x, dtype=np.int16) for x in fixed]
                        cols += [(T[:,i]+j*s)%n for i,L in enumerate(lengths)
                                 for j in range(L)]
                        A = np.column_stack(cols)
                        A.sort(axis=1)
                        A = A[np.all(A[:,1:] != A[:,:-1],axis=1)]
                        if not len(A):
                            continue
                        delta = A[:,J]-A[:,I]
                        delta = np.minimum(delta,n-delta)
                        delta.sort(axis=1)
                        good = (delta==s).sum(axis=1)==6
                        # A noninvolutory distance contributes one unordered
                        # pair per overlap; an involution contributes half.
                        seven = delta[:,6:] == delta[:,:-6]
                        six = (delta[:,5:] == delta[:,:-5]) & (delta[:,5:] != s)
                        if n%2 == 0:
                            seven &= delta[:,6:] != n//2
                            other = six.any(axis=1) | ((delta==n//2).sum(axis=1)>=3)
                        else:
                            other = six.any(axis=1)
                        good &= ~seven.any(axis=1) & other
                        A = A[good]
                        if len(A):
                            assert (A[:,0]==0).all()
                            A = A[np.gcd(np.gcd.reduce(A,axis=1),n)==1]
                            masks = (np.int64(1)<<A.astype(np.int64)).sum(axis=1)
                            shapes.update(map(int,masks))
    return shapes

def reps(n, shapes):
    units = [a for a in range(1,n) if gcd(n,a)==1]
    while shapes:
        x = shapes.pop()
        D = [i for i in range(n) if x>>i&1]
        orbit = {sum(1<<((a*(y-t))%n) for y in D) for a in units for t in D}
        shapes.difference_update(orbit)
        y = min(orbit)
        yield tuple(i for i in range(n) if y>>i&1)

def subbits(a):
    s=a
    v=1
    while s:
        v |= 1<<s
        s=(s-1)&a
    return v

SB=tuple(map(subbits,range(512)))
SM=1+sum(1<<(1<<i) for i in range(9))
BIG=SB[-1]^SM

@lru_cache(maxsize=16384)
def levels(masks):
    E=[SB[-1]]+[0]*9
    for M in masks:
        b=SB[M]&BIG
        j=1
        while b:
            old=E[j]
            E[j]|=b
            b&=old
            j+=1
    return tuple(e|SM for e in E)

def anchor_bound(n,D):
    R=[0]*n
    for i,x in enumerate(D):
        for y in D:
            R[(x-y)%n]|=1<<i
    E=levels(tuple(sorted(v for v in R[1:] if v.bit_count()>=2)))
    for k in range(2,10):
        count=E[k-1].bit_count()
        if k*count-4*(k-1)<513:
            continue
        exact=E[k-1]&BIG&~(E[k] if k<9 else 0)
        tried=set()
        while exact:
            u=exact&-exact
            exact-=u
            a=u.bit_length()-1
            if k*count-(k-1)*(1<<a.bit_count())<513:
                continue
            i=(a&-a).bit_length()-1
            J=tuple(j for j in range(9) if R[(D[i]-D[j])%n]&a==a)
            assert len(J)==k
            if J in tried:
                continue
            tried.add(J)
            z=0
            for l,j in enumerate(J):
                fresh=E[k-1]
                for b in J[:l]:
                    fresh &= ~SB[R[(D[j]-D[b])%n]]
                z+=fresh.bit_count()
            if z>=513:
                return True
    return False

def cores(n,D):
    blocks=[tuple((x-b)%n for x in D) for b in D]
    sites=set().union(*blocks)
    places={x:sum(1<<((x-b)%n) for b in D) for x in sites}
    holes={}
    for block in blocks:
        T=[(0,(1<<n)-1)]
        for x in block:
            T += [(u|(1<<x),p&places[x]) for u,p in T]
        holes.update(T)
    weights=Counter(holes.values())
    anchors={p for u,p in holes.items() if u&1 and u.bit_count()>=2 and p.bit_count()>=2}
    items=[]
    by={}
    ofs=0
    for p,w in weights.items():
        b=((1<<w)-1)<<ofs
        ofs+=w
        items.append((p,b))
        s=p
        while s:
            j=s&-s
            s-=j
            by[j]=by.get(j,0)|b
    def neighbors(p):
        v=0
        while p:
            j=p&-p
            p-=j
            v|=by[j]
        return v
    elig={k:sum(b for p,b in items if p.bit_count()>=k)
          for k in {a.bit_count() for a in anchors}}
    pools={elig[a.bit_count()]&neighbors(a) for a in anchors}
    pools={p for p in pools if p.bit_count()>=513}
    if not pools:
        return 0,[]
    graph=[(b,neighbors(p)) for p,b in items if p.bit_count()>=2]
    hard=[]
    for p in pools:
        while p.bit_count()>=513:
            new=sum(b for b,adj in graph if b&p and (adj&p).bit_count()>=513)
            if new==p:
                hard.append(p.bit_count())
                break
            p=new
    return len(pools),hard

tot=Counter()
hard=[]
for n in range(9,49):
    shapes=finite_shapes(n)
    c=Counter(raw=len(shapes))
    for D in reps(n,shapes):
        c["affine"]+=1
        if not anchor_bound(n,D):
            continue
        c["passing"]+=1
        count,h=cores(n,D)
        c["pools"]+=count
        c["cores"]+=len(h)
        if h:
            hard.append((n,D,len(h),min(h),max(h)))
    tot.update(c)
    if c["affine"]:
        print(n, dict(c), flush=True)
print("All finite two-direction models through the determinant cutoff:",dict(tot))
print("Unresolved models (a core alone is not a witness):",hard)
```
