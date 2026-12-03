```python
from itertools import product
from functools import lru_cache
from time import monotonic
import numpy as np

# Try to cover all sufficiently large dyadic q at once. At grid r, an
# integer witness w means take (q/r)*w copies of each lift. For q>=2r
# dyadic, t is then even, so the half-period offset contributes zero.
@lru_cache(None)
def patterns(r):
    d = (r,r,r,r//2,r//2)
    xs = []
    for t in range(2*r-1):
        for v in product(*(range((-t)%n, 2*r-1, n) for n in d)):
            z = 5*r-t-sum(v)
            if 0 <= z < 2*r-1:
                xs.append((z,*v,t))
    xs.sort(key=lambda x:(sum(k!=0 for k in x),-sum(k*k for k in x)))
    return np.array(xs,dtype=np.int32)

@lru_cache(120000)
def grid_witness(r,c):
    if sum(c)<5*r:
        return None
    a,b=np.array(c[:7],dtype=np.int32),np.array(c[7:],dtype=np.int32)
    X=patterns(r)
    x=X[np.all(X<=a+b,axis=1)]
    if not len(x):
        return None
    lo=np.maximum(x-a,0)
    hi=np.minimum(x,b)
    l=lo.sum(axis=1)
    h=hi.sum(axis=1)
    target=l+(-l)%r
    ok=np.flatnonzero(target<=h)
    if not len(ok):
        return None
    k=int(ok[0])
    y=lo[k].copy()
    left=int(target[k]-l[k])
    for i in np.argsort(-(hi[k]-y)):
        z=min(left,int(hi[k,i]-y[i]))
        y[i]+=z
        left-=z
    w=tuple(map(int,np.r_[x[k]-y,y]))
    assert sum(w)==5*r and sum(w[7:])%r==0
    assert all(0<=s<=v for s,v in zip(w,c))
    assert all((w[i]+w[7+i]+w[6]+w[13])%n==0
               for i,n in enumerate((r,r,r,r//2,r//2),1))
    return w

def canon(c):
    def one(a,b):
        order=[0,*sorted((1,2,3),key=lambda i:(a[i],b[i])),
               *sorted((4,5),key=lambda i:(a[i],b[i])),6]
        return tuple(a[i] for i in order)+tuple(b[i] for i in order)
    return min(one(c[:7],c[7:]),one(c[7:],c[:7]))

def cover(B,seconds):
    start=monotonic()
    grids=[2**i for i in range(1,B.bit_length())]
    used={r:0 for r in grids}
    nodes=0
    roots_done=0
    # Box convention: every actual capacity c_i is STRICTLY less than
    # q*C_i/B. Thus sum C_i <=10B rules out length 10q-6: since B|q,
    # strictness in all 14 columns gives length <=10q-14.
    @lru_cache(None)
    def visit(C):
        nonlocal nodes
        nodes+=1
        if nodes%128==0 and monotonic()-start>seconds:
            raise TimeoutError
        for r in grids:
            step=B//r
            cap=tuple((v-1)//step for v in C)
            w=grid_witness(r,cap)
            if w is None:
                continue
            # Maximize uniform slack at this resolution.
            low,high=0,max(cap)+1
            while high-low>1:
                m=(high+low)//2
                z=grid_witness(r,tuple(max(0,v-m) for v in cap))
                if z is None:
                    high=m
                else:
                    low,w=m,z
            used[r]+=1
            children=set()
            for i,k in enumerate(w):
                if k and sum(C)-C[i]+step*k>10*B:
                    children.add(canon(C[:i]+(step*k,)+C[i+1:]))
            for V in sorted(children,key=lambda x:(-sum(x),x)):
                ans=visit(V)
                if ans is not None:
                    return ans
            return None
        return C

    def layer(i):
        return tuple(B//2 if j in (0,4,5) and i!=j else B for j in range(7))
    roots=sorted({canon(layer(i)+layer(j)) for i,j in product((0,4,5),repeat=2)})
    try:
        for root in roots:
            hole=visit(root)
            if hole is not None:
                print("GRID TOO COARSE",B,"strict upper numerators",hole,
                      "sum",sum(hole),"nodes",nodes,"cuts",used,flush=True)
                return False
            roots_done+=1
        print("UNIVERSAL COVER for every dyadic q >=",2*B,
              "grid",B,"nodes",nodes,"cuts",used,"roots",roots_done,flush=True)
        return True
    except TimeoutError:
        print("TIME LIMIT grid",B,"nodes",nodes,"cuts",used,"finished roots",roots_done,flush=True)
        return False
    finally:
        visit.cache_clear()

for B,seconds in [(4,12),(8,35),(16,55),(32,75),(64,78)]:
    if cover(B,seconds):
        break
```
