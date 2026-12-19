```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement

# If B has at most two rows, evaluate D/P,D/Q and 2D/(P+Q)
# in two variables. Height-two columns force 1 above 2; the other
# f_i cells of row i contribute Sym^{f_i}. Include B1-B2 as one
# more side and count SL2 invariants. Test the endpoint implication
# on the resulting side vectors, without imposing any LR seam.
@lru_cache(None)
def inv(v):
    if not v:
        return 1
    if len(v)==1:
        return int(v[0]==0)
    if sum(v)%2 or 2*v[-1]>sum(v):
        return 0
    a,b=v[-2:]
    return sum(inv(tuple(sorted(v[:-2]+((j,) if j else ()))))
               for j in range(abs(a-b),a+b+1,2))

def nonzero(v):
    return tuple(sorted(x for x in v if x))

# A coefficient-two polygon must have four positive sides: for n>=5
# positive sides strictly inside the polygon cone, paper Prop. 5.5
# gives >=3, and a degenerate polygon gives 1. Allow one or two new
# sides in the coefficient-one neighbor by padding with two zeros.
hist=Counter()
for p in combinations_with_replacement(range(1,20),4):
    if inv(p)!=2:
        continue
    a=p+(0,0)
    for i in range(6):
        for j in range(i,6):
            for di in (-1,1):
                for dj in (-1,1):
                    b=list(a)
                    b[i]+=di
                    b[j]+=dj
                    if min(b)<0 or inv(nonzero(b))!=1:
                        continue
                    mixed=inv(nonzero(x+y for x,y in zip(a,b)))
                    assert mixed==2,(a,b,mixed)
                    hist[i==j,sum(x>0 for x in b),mixed]+=1
print("two-row test (same altered index,positive sides at one-end,mixed):",
      sorted(hist.items()),flush=True)

# Check the actual reductions against skew Schur coefficients using
# Jacobi-Trudi evaluated in TWO variables. At weight (a,b), the Schur
# multiplicity is the weight coefficient at b minus that at b-1.
# Use the dual Jacobi-Trudi-independent row recurrence, equivalently
# count all semistandard row fillings for each of those two weights.
def ssweight(inner,outer,b):
    if b<0: return 0
    states={(0,0):1}
    for i,(l,r) in enumerate(zip(inner,outer)):
        nxt=Counter()
        for (old2,m),ways in states.items():
            overlap=max(0,r-inner[i-1]) if i else 0
            prevfree=outer[i-1]-inner[i-1]-old2 if i else 0
            if prevfree<overlap: continue
            for twos in range(overlap,min(r-l,b-m)+1):
                nxt[twos,m+twos]+=ways
        states=nxt
    return sum(w for (_,m),w in states.items() if m==b)

def free(inner,D):
    r=[a-b for a,b in zip(D,inner)]
    h=[0]+[max(0,D[i]-inner[i-1]) for i in range(1,len(D))]+[0]
    f=tuple(x-h[i]-h[i+1] for i,x in enumerate(r))
    return None if min(f)<0 else f

def partitions(size,limit=None):
    if not size:
        yield ()
        return
    for v in range(min(size,limit if limit is not None else size),0,-1):
        for a in partitions(size-v,v):
            yield (v,)+a

z=Counter()
for size in range(2,20):
    for k in range(1,size):
        for U in partitions(k):
            if len(U)>2: continue
            for V in partitions(size-k):
                if len(V)>2: continue
                for extra in range(2):
                    q=len(U)+extra
                    for s in range((min(U[-1],V[0]-1) if not extra else 0)+1):
                        d=V[0]-s
                        D=tuple(d+x for x in U)+(d,)*extra+V
                        P=(d+1,)+(d,)*(q-1)+(0,)*len(V)
                        Q=(d,)*q+(1,)+(0,)*(len(V)-1)
                        if any(a>b for a,b in zip(P,D)): continue
                        x,y=free(P,D),free(Q,D)
                        if x is None or y is None: continue
                        W=tuple(a+b for a,b in zip(P,Q))
                        T=tuple(2*a for a in D)
                        m=free(W,T)
                        assert m==tuple(a+b for a,b in zip(x,y))
                        assert sum(abs(a-b) for a,b in zip(x,y))<=2
                        for b in range((size-1)//2+1):
                            v=size-1-2*b
                            e=inv(nonzero(x+(v,)));f=inv(nonzero(y+(v,)))
                            if {e,f}!={1,2}: continue
                            for I,O,j,expected in ((P,D,b,e),(Q,D,b,f),(W,T,2*b,2)):
                                assert ssweight(I,O,j)-ssweight(I,O,j-1)==expected
                            z[e,f]+=1
print("actual normalized two-row cases (endpoint order, count)",sorted(z.items()))
```
