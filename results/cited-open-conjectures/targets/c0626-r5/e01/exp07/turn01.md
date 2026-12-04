```python
import itertools
from collections import Counter
import numpy as np

rng = np.random.default_rng(470729)
h = np.array(list(itertools.product(range(3), repeat=6)), dtype=np.int32)
H = h.sum(axis=1)
lo = np.zeros((3, 3, 3), dtype=np.int32)
hi = lo.copy()
ok = np.zeros_like(lo, dtype=bool)
unit = ok.copy()
for a, b, z in itertools.product(range(3), repeat=3):
    s = sorted({x+y for x in range(a+1) for y in range(b+1) if (x-y+z)%3 == 0})
    if s:
        lo[a,b,z], hi[a,b,z], ok[a,b,z] = s[0], s[-1], True
        unit[a,b,z] = any(y == x+1 for x,y in zip(s,s[1:]))
        assert s == list(range(s[0], s[-1]+1, 1 if unit[a,b,z] else 2))

def profiles(a,b,V,c):
    K = 2*len(a)+1
    z = (h @ V.T) % 3
    L, U = lo[a,b,z].sum(1), hi[a,b,z].sum(1)
    first = np.maximum(0,(K-H-U+2)//3)
    last = np.minimum(((c-h)//3).sum(1),(K-H-L)//3)
    first += (~unit[a,b,z].any(1)) * ((K-H-L-first)%2)
    return (h<=c).all(1) & ok[a,b,z].all(1) & (first<=last)

def axes(r, mode):
    if mode == "small_defect":
        d = int(rng.integers(5,12))
        removals = rng.choice(4*r,d,replace=False)
        slots = np.full(2*r,2)
        np.subtract.at(slots,removals//2,1)
        return slots[:r],slots[r:]
    if mode == "deleted_axes":
        a,b = np.full(r,2),np.full(r,2)
        q = int(rng.integers(2,min(r,7)+1))
        a[:q]=0
        b[:q]=0
        return a,b
    if mode == "one_sided":
        a,b = np.full(r,2),np.zeros(r,dtype=int)
        for i in rng.choice(r,int(rng.integers(0,5)),replace=False):
            a[i],b[i] = rng.integers(0,3,size=2)
        return a,b
    return rng.integers(0,3,r),rng.integers(0,3,r)

def mult(C,mode):
    if C<=12 and mode%2==0:
        c=np.ones(6,dtype=int)
        c[rng.choice(6,C-6,replace=False)]+=1
        return c
    p = rng.dirichlet(np.full(6,[0.12,1.,8.][mode%3]))
    return 1+rng.multinomial(C-6,p)

def matrix(r,a,b,style):
    if style==0:
        return rng.integers(0,3,(r,6),dtype=np.int32)
    if style==1:
        V=rng.integers(0,3,(r,6),dtype=np.int32)
        V[(a==2)&(b==2)]=0
        return V
    if style==2:
        q=int(rng.integers(1,4))
        return (rng.integers(0,3,(r,q))@rng.integers(0,3,(q,6))%3).astype(np.int32)
    if style==3:
        V=np.zeros((r,6),dtype=np.int32)
        for j in range(6):
            pos=rng.choice(r,int(rng.integers(1,min(4,r)+1)),replace=False)
            V[pos,j]=rng.integers(1,3,len(pos))
        return V
    if style==4:
        V=np.tile(rng.integers(0,3,6),(r,1))
        bad=(a!=2)|(b!=2)
        mut=(rng.random((r,6))<0.13) & bad[:,None]
        V[mut]=rng.integers(0,3,np.count_nonzero(mut))
        return V.astype(np.int32)
    V=rng.integers(0,3,(r,6),dtype=np.int32)
    V[(a==2)&(b==0)]=rng.integers(0,3,6)
    return V

def checked(score,a,b,V,c):
    # Independent Boolean length convolution: no interval or parity shortcut.
    K=2*len(a)+1
    mask=(1<<(K+1))-1
    count=0
    for hh in itertools.product(*(range(min(2,int(j))+1) for j in c)):
        bits=1
        for ai,bi,row in zip(a,b,V):
            z=sum(int(v)*u for v,u in zip(row,hh))
            lens={x+y for x in range(int(ai)+1) for y in range(int(bi)+1) if (x-y+z)%3==0}
            B=0
            for l in lens:
                B|=bits<<l
            bits=B&mask
            if not bits: break
        for cj,u in zip(c,hh):
            B=0
            for l in range(u,min(int(cj),K)+1,3):
                B|=bits<<l
            bits=B&mask
        count+=(bits>>K)&1
    assert count==score,(count,score)

for r in (10,19,28):
    for mode in ("small_defect","deleted_axes","one_sided","mixed"):
        hist=Counter()
        best=None
        h0=0
        for j in range(600):
            while True:
                a,b=axes(r,mode)
                C=4*r+1-int(sum(a)+sum(b))
                if C>=6: break
            c=mult(C,j)
            V=matrix(r,a,b,j%6)
            q=profiles(a,b,V,c)
            n=int(q.sum())
            hist[n]+=1
            h0+=int(q[0])
            if best is None or n<best[0]:
                best=(n,a.copy(),b.copy(),V.copy(),c.copy())
            if n==0: break
        n,a,b,V,c=best
        checked(*best)
        print("r",r,mode,"trials",sum(hist.values()),"h0_hits",h0,
              "min_good_profiles",n,"attained",hist[n],"zero_hits",hist[0],flush=True)
        if n<=2:
            print("  a,b,c",a.tolist(),b.tolist(),c.tolist(),
                  "V_rows",["".join(map(str,row)) for row in V],flush=True)
        if n==0: raise SystemExit
```
