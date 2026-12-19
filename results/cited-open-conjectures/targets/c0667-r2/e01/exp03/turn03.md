```python
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.linalg import eigvalsh

# Use the uniform half-tree bound from turn 2 to screen at 15/2,
# then isolate the actual eigenvalues for every unscreened placement.
# Include orders below 21 to find the closest miss there as well.
D = 1024
P = {}
for k in range(2, 98):
    lo, hi, W = 2*D-1, (k+3)*D, D*D
    while hi-lo > 1:
        m = (lo+hi)//2
        y = m*m
        if (2*y >= 9*W and y >= (k+1)*W
                and (2*y-9*W)*(y-(k+1)*W) >= 4*W*W):
            hi = m
        else:
            lo = m
    a, b = 0, 1
    for t in range(100):
        P[k,t] = F(b, D**t)
        a,b = b,hi*b-W*a

def lower(n,k,s):
    L, h = n-1-2*k-2*s, n//2
    mass = 1/(2+F(4)/(k+1-F(9,2))**2) if k>=4 else F(1,h)
    alpha2 = mass / P[k,(L-1)//2]**2
    if k==2:
        alpha2 = min(alpha2,F(1,h**3))
    return alpha2 if L%2 else 2*alpha2/(k+1)

@lru_cache(None)
def comparator(n):
    return max(((j-1)**(n-2*j-2),j) for j in range(3,(n-2)//2+1))

@lru_cache(None)
def gap(n,k,s=0,d=0):
    L = n-1-2*k-2*s
    m = L+1+2*bool(k)+2*s
    A = np.zeros((m,m))
    def edge(i,j,w=1):
        A[i,j] = A[j,i] = w
    for i in range(L):
        edge(i,i+1)
    j = L+1
    if k:
        for i in (0,L):
            edge(i,j,k**0.5)
            j += 1
    for i in (d,L-d):
        for _ in range(s):
            edge(i,j)
            i,j = j,j+1
    approx = eigvalsh(A,subset_by_index=(m-2,m-1),check_finite=False)
    bits = max(60,(comparator(n)[0].bit_length()+1)//2+28)
    den = 1 << bits
    W = den*den

    @lru_cache(None)
    def above(j):
        # Nonintegral dyadics cannot be eigenvalues of an integer adjacency matrix.
        M = 2*j+1
        assert M>0
        u,v = 0,1
        for _ in range(s):
            u,v = v,M*v-W*u
            assert v>0
        prev,cur,old = 0,1,1
        sign,changes = 1,0
        for i in range(L+1):
            if k and i in (0,L):
                a,b = M*M-k*W,M
            elif s and i in (d,L-d):
                a,b = M*v-W*u,v
            else:
                a,b = M,1
            q = a*cur-W*b*old*prev
            if q:
                sg = 1 if q>0 else -1
                changes += sg!=sign
                sign = sg
            prev,cur,old = cur,q,b
        assert cur
        return changes

    boxes = []
    for rank,val in zip((2,1),approx):
        c = round(float(val)*den/2)
        w = 1 << (bits-44)
        while above(c-w)<rank or above(c+w)>=rank:
            w *= 2
        lo,hi = c-w,c+w
        while hi-lo>1:
            mid = (lo+hi)//2
            if above(mid)>=rank:
                lo=mid
            else:
                hi=mid
        boxes.append((2*lo+1,2*hi+1))
    (bl,bh),(al,ah) = boxes
    assert al>bh
    return al-bh,ah-bl,den

@lru_cache(None)
def best_comet(n):
    vals = [gap(n,j) for j in range((n-2)//2+1)]
    ck = min(range(len(vals)),key=lambda j:vals[j][1])
    cl,ch,den = vals[ck]
    assert all(ch<a for j,(a,b,_) in enumerate(vals) if j!=ck)
    return cl,ch,den,ck

cut = F(15,2)
small, close = [], []
direct = screened = direct_large = 0
for n in range(12,200):
    B,_ = comparator(n)
    for k in range(2,(n-8)//2+1):
        weak = lower(n,k,2)
        allclear = n>=21 and weak**2*B > cut**2
        for s in range(2,(n-4-2*k)//2+1):
            L = n-1-2*k-2*s
            nd = (L-1)//2
            if allclear or (n>=21 and lower(n,k,s)**2*B > cut**2):
                screened += nd
                continue
            cl,ch,den,ck = best_comet(n)
            for d in range(1,nd+1):
                gl,gh,Dn = gap(n,k,s,d)
                direct += 1
                direct_large += n>=21
                assert Dn==den and (gl>ch or gh<cl)
                rec = (F(gl,ch),F(gh,cl),(n,L,k,s,d,ck),(gl,gh,cl,ch,den))
                if n<21:
                    small.append(rec)
                elif rec[0]<=cut:
                    close.append(rec)
    if n in (20,45,199):
        print("through n, screened, direct:",n,screened,direct,flush=True)

small.sort()
print("n<=20: placements, losses to comet:",len(small),sum(a>1 for a,b,o,v in small))
print("closest n<=20:",small[0][2:], "separated:",small[0][1]<min(r[0] for r in small[1:]))
print("n>=21: direct, screened, not certified above 15/2:",direct_large,screened,len(close))
for a,b,o,v in sorted(close)[:12]:
    print("(n,L,k,s,d,comet_k); (Glo,Ghi,Clo,Chi,den):",o,v)
if close:
    x=min(close)
    print("closest separated:",x[1]<min([cut]+[r[0] for r in close if r!=x]))
cl,ch,den,ck = best_comet(21)
for d in range(1,5):
    gl,gh,_ = gap(21,3,2,d)
    print("n=21,L=10,k=3,s=2,d; gap/comet in integer hundredths:",
          d,(100*gl)//ch,-(-100*gh//cl))
```
