```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic
import numpy as np

P = [(p, (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
     for p in permutations(range(3))]
@lru_cache(None)
def blocks(u,s):
    return tuple((x,y,z,g,h) for x in range(1,u+1) for y in range(1,u+1)
                 for z in [s-x-y] if 1<=z<=u
                 for g in range(max(0,y-x),min(y,2)+1)
                 for h in range(max(0,z-y),min(z,2)+1))
@lru_cache(None)
def terms(B,M,u):
    x,y,z,g,h=B
    n=(x+g+h,y+h,z); l=(g+h,h,0); C=Counter()
    for p,sg in P:
        d=tuple(M*(n[i]-l[p[i]])+p[i]-i for i in range(3))
        if min(d)>=0 and max(d)<=M*u: C[tuple(sorted(d))]+=sg
    return {k:v for k,v in C.items() if v}
@lru_cache(maxsize=60000)
def pred(sh,d):
    ans=[]
    def f(i,left,t):
        if i==len(sh):
            if not left: ans.append(tuple(x for x in t if x))
            return
        nxt=sh[i+1] if i+1<len(sh) else 0
        for z in range(max(0,left-nxt),min(left,sh[i]-nxt)+1):
            f(i+1,left-z,t+(sh[i]-z,))
    f(0,d,())
    return ans
@lru_cache(maxsize=300000)
def K(sh,r):
    if not sh: return int(not r)
    if len(sh)>len(r): return 0
    x=y=0
    for i,v in enumerate(sh):
        x+=v; y+=r[-1-i]
        if x<y: return 0
    if len(sh)==1: return 1
    return sum(K(t,r[:-1]) for t in pred(sh,r[-1]))
@lru_cache(maxsize=500)
def design(Bs,M,u):
    T=[terms(B,M,u) for B in Bs]; keys=sorted(set().union(*T))
    ind={k:i for i,k in enumerate(keys)}
    A=np.zeros((len(Bs),len(keys)),dtype=np.int64)
    for i,row in enumerate(T):
        for k,v in row.items(): A[i,ind[k]]=v
    return A,keys
def mat(X,Y,d,e,mu,M):
    A,U=design(X,M,mu[0]); B,V=design(Y,M,mu[0])
    shape=tuple(M*x for x in mu)
    C=np.array([[K(shape,tuple(sorted(x for x in s+t+(M*d,M*e) if x)))
                 for t in V] for s in U],dtype=np.int64).reshape(len(U),len(V))
    assert 36*int(C.max(initial=0)) < 2**63
    return A@C@B.T

# LR rule on the small Grassmannian index shapes. Keep only coefficient-one
# equalities, so the exact Horn factorization theorem applies on a hit wall.
@lru_cache(None)
def schub(I,J,T):
    def part(S): return tuple(reversed([v-i for i,v in enumerate(S)]))
    l,m,n=map(part,(I,J,T))
    if any(x>y for x,y in zip(l,n)) or sum(l)+sum(m)!=sum(n): return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    grid={}; used=[0]*len(m)
    def visit(t):
        if t==len(cells): return 1
        i,j=cells[t]; s=0
        for v in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),len(m)-1)+1):
            if used[v]==m[v] or (v and used[v]==used[v-1]): continue
            used[v]+=1; grid[i,j]=v
            s+=visit(t+1)
            del grid[i,j]; used[v]-=1
            if s>=2: return 2
        return s
    return visit(0)

horn=[]
for k in (1,7,2,6,3,5,4):
    sets=list(combinations(range(8),k)); low=k*(k-1)//2
    for T in sets:
        for I in sets:
            if any(i>t for i,t in zip(I,T)): continue
            # A crossing contributes at least |mu| to lambda_I-lambda_T,
            # strictly larger than sum_{i in T} a_i since every a_i>0.
            if any(sum(i<cut for i in I)!=sum(t<cut for t in T) for cut in (3,4,7)):
                continue
            Jlist=[J for J in sets if sum(J)-low==sum(T)-sum(I) and schub(I,J,T)==1]
            if not Jlist: continue
            coeff=tuple(-int(i in T) for i in range(8))+tuple(
                sum(i<cut for i in I)-sum(t<cut for t in T) for cut in (1,2,5,6))
            horn.append((coeff,Jlist))

def walls(mu):
    mp=mu+(0,)*(8-len(mu))
    best={}
    for c,Js in horn:
        rhs=min(sum(mp[j] for j in J) for J in Js)
        best[c]=min(best.get(c,rhs),rhs)
    return np.array([c+(v,) for c,v in best.items()],dtype=np.int16)

def screen(mu):
    N,u=sum(mu),mu[0]; W=walls(mu); st=Counter(); ex={}
    chunks=[]; profiles=0
    for d in range(1,u+1):
        for e in range(d,u+1):
            S=N-d-e
            for i in range(3,S//2+1):
                X,Y=blocks(u,i),blocks(u,S-i)
                if not X or not Y: continue
                A=mat(X,Y,d,e,mu,1)
                mask=A==3
                if i==S-i:
                    mask=np.triu(mask); profiles+=len(X)*(len(X)+1)//2
                else: profiles+=A.size
                xx,yy=np.nonzero(mask)
                if not len(xx): continue
                bx=np.asarray(X,dtype=np.int16)[xx]; by=np.asarray(Y,dtype=np.int16)[yy]
                R=np.ones((len(xx),13),dtype=np.int16)
                R[:,:3]=bx[:,:3]; R[:,3]=d; R[:,4:7]=by[:,:3]; R[:,7]=e
                R[:,8:10]=bx[:,3:]; R[:,10:12]=by[:,3:]
                chunks.append(R)
    st['profiles']=profiles
    if not chunks: return st,ex
    R=np.concatenate(chunks); st['base3']=len(R)
    for i in range(0,len(W),16):
        if not len(R): break
        Z=R@W[i:i+16].T
        assert np.min(Z)>=0
        R=R[np.all(Z>0,axis=1)]
    st['strict']=len(R)
    for row in R.tolist():
        x,y,z,d,t,v,w,e,g,h,j,k,_=row
        B=(x,y,z,g,h); C=(t,v,w,j,k)
        h2=int(mat((B,),(C,),d,e,mu,2)[0,0])
        st[h2]+=1
        ex.setdefault(h2,(mu,B,C,d,e))
        if h2 not in (5,6):
            print("DISCREPANCY:",mu,B,C,d,e,3,h2,flush=True); raise SystemExit
    return st,ex

start=monotonic(); total=Counter(); first={}; last=None
for u in range(3,9):
    sub=Counter()
    mus=sorted({(u,)*p+(v,)*q for p in range(1,7) for q in range(1,8-p)
                for v in range(1,u)},key=lambda m:(sum(m),m))
    for ix,mu in enumerate(mus):
        st,ex=screen(mu); sub.update(st); total.update(st); last=(u,ix+1,len(mus),mu)
        for h,x in ex.items(): first.setdefault(h,x)
        if (ix+1)%35==0 or ix+1==len(mus) or monotonic()-start>243:
            print("u,completed,of",u,ix+1,len(mus),"subtotal",dict(sub),
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>243: break
    if monotonic()-start>243: break
print("TOTAL",dict(total),"last",last,"first strict examples",first,flush=True)
```
