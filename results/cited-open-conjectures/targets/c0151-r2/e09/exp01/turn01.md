```python
from itertools import combinations
from fractions import Fraction as F
import numpy as np
import sympy as sp

class Screen:
    def __init__(self, A):
        self.A = A = np.asarray(A, dtype=np.int64)
        h = len(A)
        self.x, self.y = x, y = np.triu_indices(h)
        self.a, self.b = a, b = np.where(np.triu(A, 1))
        self.base = 4*A[x,y]
        tri = [(i,j,k) for i,j,k in combinations(range(h),3)
               if A[i,j] and A[i,k] and A[j,k]]
        index = {t:i+1 for i,t in enumerate(tri)}
        grams = np.zeros((1+len(tri),len(x)),dtype=np.int8)
        for i,t in enumerate(tri,1):
            adj = A[list(t)]
            count = adj.sum(axis=0)
            label = np.where(count==3,3,np.argmin(adj,axis=0))
            grams[i] = ((count[x]>=2)&(count[y]>=2))*(4*(label[x]==label[y]).astype(int)-1)
        cn = [np.flatnonzero(A[i]&A[j]) for i,j in zip(a,b)]
        width = max(map(len,cn),default=0)
        self.c = np.full((len(a),width),h,dtype=int)
        ids = np.zeros_like(self.c)
        for e,cs in enumerate(cn):
            self.c[e,:len(cs)] = cs
            ids[e,:len(cs)] = [index[tuple(sorted((a[e],b[e],k)))] for k in cs]
        self.grams = grams[ids]

    def run(self, w):
        w = np.asarray(w,dtype=np.int64)
        n = int(w.sum())
        assert 49*n**4 < 2**63 and min(w)>0
        delta = F(int(w @ self.A @ w),n*n)
        if delta < F(9,16):
            return None
        wc = np.append(w,0)[self.c]
        t = wc.sum(axis=1)
        # S[e,x,y] = 4 * sum_c w_c (A_xy + K_abc(x,y)).
        # Squaring sums over independent c,d, including c=d.
        S = t[:,None]*self.base + np.einsum('ec,ecp->ep',wc,self.grams)
        xy = w[self.x]*w[self.y]*(1+(self.x!=self.y))
        z = (S*S) @ xy - 9*n*n*t*t
        ew = w[self.a]*w[self.b]
        # Python integers for the degree-six totals.
        num = sum(int(k)*int(v) for k,v in zip(ew,z))
        den = sum(int(k)*int(v)**2 for k,v in zip(ew,t))
        assert den>0
        return delta,F(num,16*n*n*den),F(2*num,16*n**6)

    def spectrum(self, w):
        n = sum(map(int,w))
        Q = sp.Matrix((self.A*np.asarray(w,dtype=np.int64)).tolist())
        p = Q.charpoly().as_poly()
        intervals = p.intervals(eps=sp.Rational(1,10**7))
        lo=hi=F(0)
        for (u,v),m in intervals:
            u,v=F(u),F(v)
            assert u>=0 or v<=0
            if u>=0:
                lo += m*u*u
                hi += m*v*v
        T = F(9*n*n,16)
        print("  spectral D enclosure:",T-hi,T-lo,flush=True)
        if len(w)<=12:
            print("  quotient charpoly:",sp.factor(p.as_expr()),flush=True)

def show(tag,B,w):
    out=B.run(w)
    print(tag,"n",sum(w),"(density, weighted excess, six-draw excess)",out,flush=True)
    if out and out[1]>0:
        print("  bags",list(map(int,w)),flush=True)
        B.spectrum(w)
    return out

def parts(labels):
    l=np.array(labels)
    return (l[:,None]!=l[None,:]).astype(int)

A=np.kron(np.eye(2,dtype=int),parts(range(4)))
show("two components",Screen(A),[6]*4+[1]*4)
ix=[0,0,1,2,3,4,5,6,7]
C=A[np.ix_(ix,ix)].copy()
C[0,5]=C[5,0]=1
show("bridge",Screen(C),[1,5,6,6,6,1,1,1,1])
show("four-partite calibration",Screen(parts(range(4))),[1,1,2,2])

pairs=list(combinations(range(9),2))
kg=Screen([[int(set(p).isdisjoint(q)) for q in pairs] for p in pairs])
cycle={(0,1),(1,2),(2,3),(3,4),(0,4)}
for k in (1,10,16,22,50):
    w=[8*k if p in cycle else 9*k if p in {(5,6),(7,8)} else 1 for p in pairs]
    out=show("KG stress k="+str(k),kg,w)
    if out and out[1]>0:
        break
rng=np.random.default_rng(41309)
best=None
eligible=0
for j in range(240):
    if j%3==0:
        w=rng.integers(1,21,36)
    elif j%3==1:
        w=rng.integers(1,5,36)
        for p in [(0,1),(2,3),(4,5),(6,7)]:
            w[pairs.index(p)]=rng.integers(20,151)
    else:
        w=np.array([rng.integers(20,121) if p in cycle|{(5,6),(7,8)}
                    else rng.integers(1,6) for p in pairs])
    out=kg.run(w)
    if out:
        eligible+=1
        if best is None or out[1]>best[0]:
            best=(out[1],j,list(map(int,w)))
        if out[1]>0:
            show("independent KG "+str(j),kg,w)
            break
print("independent KG eligible",eligible,"max (excess,index,bags)",best,flush=True)

A=np.zeros((20,20),dtype=int)
mask=int("2f5babdeeeedddbebffeffe7ff1a76057ffbb7fddbf776fc",16)
for k,(i,j) in enumerate(combinations(range(20),2)):
    A[i,j]=A[j,i]=(mask>>k)&1
show("near-core 20-type",Screen(A),[20,42,73,1,1,36,143,59,1,42,66,58,37,46,47,92,26,50,69,51])

# Every complete three- or four-partite graph saturates the kernel.
# Test removal of just one edge, separating its endpoints into singleton bags.
for r in (3,4):
    B=parts(list(range(r))+[0,1])
    B[-1,-2]=B[-2,-1]=0
    S=Screen(B)
    found=False
    for total in range(r+2,46):
        for cuts in combinations(range(1,total-2),r-1):
            sizes=np.diff((0,)+cuts+(total-2,)).tolist()
            if sizes[0]>sizes[1] or sizes[2:]!=sorted(sizes[2:]):
                continue
            w=sizes+[1,1]
            out=S.run(w)
            if out and out[1]>0:
                show("first single missing edge r="+str(r),S,w)
                found=True
                break
        if found: break
    if not found: print("no eligible one-edge failure through n=45 at r",r,flush=True)
```
