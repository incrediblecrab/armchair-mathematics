```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="phi_koszul_", dir=".")).resolve()
src = r'''
from itertools import product, combinations
from functools import lru_cache

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def raisej(B,j,d):
    return B[:j]+(add(B[j],d),)+B[j+1:]
def inc(v,k,a):
    if k is None or not a: return
    v[k]=v.get(k,0)+a
    if not v[k]: del v[k]
def parity(xs):
    return (-1)**sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])

class Block:
    # Orbit-projected monomials, not unnormalized orbit sums.
    def __init__(self,w,m,res,sym,eps):
        self.w,self.m,self.res,self.sym,self.eps=w,m,res,sym,eps
        self.n=len(res)
        self.orders=sorted((d for d in product(*(range(v+1) for v in w))
                            if sum(d)>0 and sum(d)%m==0),key=lambda d:(sum(d),d))
        self.target=list(self.labels(w))
        self.tidx={B:i for i,B in enumerate(self.target)}
        self.dom=[(d,B) for d in self.orders for B in self.labels(sub(w,d))]
        self.didx={v:i for i,v in enumerate(self.dom)}
        self.midx={}
        self.C=[]; self.L=[]; self.F=[]; self.K=[]; self.Klabels=[]
        for d,B in self.dom:
            c={}; l={}; f={}
            for j in range(self.n):
                A=raisej(B,j,d)
                X,s=self.fold(A)
                if s:
                    k=self.tidx[X]
                    inc(c,k,s); inc(l,k,s*sum(B[j]))
                Y,t=self.mark(A,j)
                if t:
                    k=self.midx.setdefault(Y,len(self.midx))
                    inc(f,k,t)
            self.C.append(c); self.L.append(l); self.F.append(f)
        for d,e in combinations(self.orders,2):
            v=sub(sub(w,d),e)
            if min(v)<0: continue
            for B in self.labels(v):
                k={}
                for a,b,sg in ((d,e,1),(e,d,-1)):
                    for j in range(self.n):
                        A,s=self.fold(raisej(B,j,b))
                        if s: inc(k,self.didx[a,A],sg*s)
                if k:
                    self.K.append(k); self.Klabels.append((d,e,B))
        self.FK=[self.apply(self.F,k) for k in self.K]
        assert all(not self.apply(self.C,k) for k in self.K)
    @staticmethod
    def apply(cols,v):
        out={}
        for i,a in v.items():
            for j,b in cols[i].items(): inc(out,j,a*b)
        return out
    def fold(self,B):
        if self.sym=="all":
            if len(set(B))<self.n: return None,0
            return tuple(sorted(B)),parity(B)
        if B[0]==B[1] and self.eps==-1: return None,0
        if B[0]>B[1]: return (B[1],B[0])+B[2:],self.eps
        return B,1
    def mark(self,B,j):
        if self.sym=="all":
            rest=B[:j]+B[j+1:]
            if len(set(rest))<len(rest): return None,0
            return (B[j],tuple(sorted(rest))),(-1)**j*parity(rest)
        if j==0: return (0,B),1
        if j==1: return (0,(B[1],B[0])+B[2:]),self.eps
        A,s=self.fold(B)
        return (j,A),s
    @lru_cache(None)
    def labels(self,w):
        def rec(j,left,B):
            if j==self.n-1:
                if sum(left)%self.m!=self.res[j]: return
                A=B+(left,)
                if A==self.fold(A)[0]: yield A
                return
            for v in product(*(range(x+1) for x in left)):
                if sum(v)%self.m!=self.res[j]: continue
                if self.sym=="all" and B and B[-1]>=v: continue
                if self.sym=="swap" and j==1 and (B[0]>v or (B[0]==v and self.eps==-1)): continue
                yield from rec(j+1,sub(left,v),B+(v,))
        return tuple(sorted(rec(0,w,())))

def mat(cols,h):
    import sympy as sp
    return sp.SparseMatrix(h,len(cols),{(i,j):v for j,c in enumerate(cols) for i,v in c.items()})
'''
(work/"blocks.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from blocks import *
import sympy as sp
print("WORK", work, "sympy",sp.__version__,flush=True)
try:
    import flint
    print("flint",flint.__version__)
except ImportError:
    print("no flint")
for w in [(2,2,2),(3,2,2)]:
    b=Block(w,1,(0,)*5,"all",-1)
    C,L,F,FK=(mat(cols,h) for cols,h in [(b.C,len(b.target)),(b.L,len(b.target)),
                                            (b.F,len(b.midx)),(b.FK,len(b.midx))])
    N=C.nullspace()
    FN=F*sp.Matrix.hstack(*N) if N else sp.zeros(F.rows,0)
    piv=FK.row_join(FN).rref()[1]
    inds=[i-FK.cols for i in piv if i>=FK.cols]
    ranks=(F.rank(),C.rank(),FK.rank())
    print(w,"C,F,FK shapes",C.shape,F.shape,FK.shape,"ranks F,C,FK",ranks,
          "gap",ranks[0]-ranks[1]-ranks[2],"quotient basis indices in null(C)",inds)
    for i in inds[:2]:
        print(" representative",[(b.dom[j],v) for j,v in enumerate(N[i]) if v])
    # Krylov test on the lowering pencil A=C^t+qL^t.  If its entire
    # classical kernel lifts, flatness also lifts every transpose relation.
    A,D=C.T,L.T
    J=list(A.rref()[1]); R=list(A[:,J].T.rref()[1])
    T=sp.zeros(A.cols)
    T[J,:]=A[R,J].inv()*D[R,:]
    V=sp.Matrix.hstack(*A.nullspace())
    dims=[V.cols]
    while True:
        assert (D-A*T)*V==sp.zeros(A.rows,V.cols), "nonzero pivot complement; inspect obstructions"
        Z=V.row_join(T*V)
        p=Z.rref()[1]
        if len(p)==V.cols: break
        V=Z[:,list(p)]; dims.append(V.cols)
    print(" harmonic lift: pivot minor",A[R,J].det(),"stable Krylov dimensions",dims,flush=True)
for eps in [1,-1]:
    b=Block((8,7),3,(0,0,1,2),"swap",eps)
    print("G(3,4)",eps,"target,domain,active marked rows,K columns",len(b.target),len(b.dom),
          len(b.midx),len(b.K),"nnz C,F,FK",*[sum(map(len,a)) for a in [b.C,b.F,b.FK]],flush=True)
```
