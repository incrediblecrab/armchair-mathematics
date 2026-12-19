```python
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import csc_matrix, hstack

p, m = 65537, 17
rs = [(0,1,2,4,8,16), (0,3,5,7,11,13), (0,1,1,1,1,1)]
zero = (0,)*6

@lru_cache(None)
def comps(t,n=6):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

def shift(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:]

def add(v,i,c):
    a=v.get(i,0)+c
    if a: v[i]=a
    else: v.pop(i,None)

def axpy(v,c,w):
    for i,a in w.items(): add(v,i,c*a)

@lru_cache(None)
def quotient(t):
    if t<0: return {},[],[]
    raw=[(h,u) for h in range(1,6) for u in comps(t)]
    ix={x:i for i,x in enumerate(raw)}
    E={}
    # e_h is the oriented 4-form omitting columns 0 and h after the
    # k=1 mixed slot eliminates the exterior generator at column 0.
    for k in range(2,t+1):
        for h,j in combinations(range(1,6),2):
            for u in comps(t-k):
                v={}
                for a,b,sg in [(h,j,1),(j,h,-1)]:
                    add(v,ix[a,shift(u,b,k)],sg)
                    add(v,ix[a,shift(shift(u,b,1),0,k-1)],-sg)
                while v:
                    i=max(v); c=v[i]
                    if i in E: axpy(v,-c,E[i]); continue
                    if c==-1: v={a:-b for a,b in v.items()}
                    elif c!=1: v={a:Fraction(b,c) for a,b in v.items()}
                    E[i]=v
                    break
    free=[i for i in range(len(raw)) if i not in E]
    fi={i:a for a,i in enumerate(free)}
    nf=[]
    for i in range(len(raw)):
        if i not in E: nf.append({fi[i]:1}); continue
        v={}
        for j,c in E[i].items():
            if j!=i: axpy(v,-c,nf[j])
        assert all(int(x)==x for x in v.values())
        nf.append({j:int(x) for j,x in v.items()})
    return ix,[raw[i] for i in free],nf

def dim(t):
    return len(quotient(t)[1])

ix,_,nf=quotient(3)
for h in range(1,6):
    for j in range(6):
        w={}
        for i,l,sg in [(j,j,1),(0,j,-1),(j,h,-1),(0,h,1)]:
            v=shift(shift(shift(zero,j,1),i,1),l,1)
            axpy(w,sg,nf[ix[h,v]])
        assert not w
print("Verified all cubic identities z_j(z_j-z_0)(z_j-z_h)e_h=0 over Z.",flush=True)

@lru_cache(None)
def op(t,k,r,q,kind="U"):
    ix,free,nf=quotient(t)
    rr,cc,vv=[],[],[]
    for c,(h,u) in enumerate(quotient(t-k)[1]):
        if kind=="U":
            terms=[(shift(u,j,k),1+q*(r[j]+m*(u[j]+k*(j in (0,h)))))
                   for j in range(6)]
        elif kind=="A":
            terms=[(shift(u,0,1),1),(shift(u,h,1),1)]
        else:
            assert kind=="B"
            terms=[(shift(shift(u,0,1),h,1),1)]
        w={}
        for v,s in terms: axpy(w,s,nf[ix[h,v]])
        for i,a in w.items():
            rr.append(i); cc.append(c); vv.append(a)
    return csc_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                      shape=(len(free),dim(t-k)))

def rankminor(M):
    B=M.toarray()
    b=0; det=1
    for j in range(B.shape[1]):
        ids=np.flatnonzero(B[b:,j]%p)
        if not len(ids): continue
        i=b+int(ids[0])
        if i!=b: B[[b,i]]=B[[i,b]]
        c=int(B[b,j]%p); det=det*c%p
        row=(B[b,j:]%p)*pow(c,-1,p)%p
        ids=np.flatnonzero(B[b+1:,j]%p)+b+1
        if len(ids): B[ids,j:]-=(B[ids,j]%p)[:,None]*row[None,:]
        b+=1
        if b==B.shape[0]: break
    return b,det

def iszero(M):
    M.eliminate_zeros()
    return M.nnz==0

u1r={}
for t in range(11):
    start=monotonic()
    N=dim(t); r=rs[0]
    for q in (0,1,2):
        U=lambda s,k: op(s,k,r,q)
        A=lambda s: op(s,1,r,0,"A")
        B=lambda s: op(s,2,r,0,"B")
        for k in range(3,t+1):
            assert iszero(U(t,k)-U(t,k-1)@A(t-k+1)+U(t,k-2)@B(t-k+2)),(t,k,q)
        if t>=3:
            syz=U(t,1)@(U(t-1,2)+m*q*B(t-1))-U(t,2)@(U(t-2,1)+m*q*A(t-2))
            assert iszero(syz),(t,q)
    u1r[t]=rankminor(op(t,1,r,0))
    Kmin=u1r[t-2][0] if t>=3 else 0
    cols=dim(t-1)+dim(t-2)
    upper=min(N,cols-Kmin)
    def pairrank(r,q):
        return rankminor(hstack([op(t,k,r,q) for k in (1,2)],format="csc"))
    low=pairrank(r,0)
    vals=[pairrank(a,1) for a in rs] if t<=6 else [pairrank(r,1)]
    raw=5*comb(t+5,5)+10*comb(t+4,5)
    print("t,D,raw,ext_quot,cols,U1(rank,minor),formal_upper,pair0(rank,minor),"
          "pair1(rank,minor),harm_if_tight,sec:",
          t,27+17*t,raw,N,cols,u1r[t],upper,low,vals,N-upper,
          round(monotonic()-start,2),flush=True)
    if low[0]!=upper or any(v[0]!=upper for v in vals):
        print("Rank bounds did not meet; investigate this degree.",flush=True)
        break
    if low[0]==N:
        print("First zero classical quotient. All higher classical quotients vanish:"
              " the quotient by p1,p2 is a graded polynomial module generated in degree 0.",
              flush=True)
        break
```
