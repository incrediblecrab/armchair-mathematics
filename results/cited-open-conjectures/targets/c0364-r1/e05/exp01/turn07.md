```python
import itertools, math, time, hashlib
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = time.monotonic()
V = [(i,j) for i in range(9) for j in range(9-i)]
ix = {v:k for k,v in enumerate(V)}
I = [v for v in V if min(*v,8-sum(v))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(v,k):
    a,b = D[k%6]
    return v[0]+a,v[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t = (nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[v] for v in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
blocked=[]
for side in ([(i,0) for i in range(1,8)],[(8-i,i) for i in range(1,8)],
             [(0,8-i) for i in range(1,8)]):
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side]
    assert all(len(z)==2 for z in pairs)
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object)
def possible(t):
    walls=blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
    J=np.array([i for i in range(84) if not walls>>i&1],dtype=int)
    M=B[:,J]; k=len(J)
    if not M.sum(axis=1).any(): return J
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x=rat(r.x[:k]); y=rat(-r.eqlin.marginals); stress=M.T@y
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0
    assert np.all((x>0)!=(stress>0))
    return J[x>0]
def ker(T):
    n=T.shape[1]; p=1009; G=T.copy()%p; piv=[]
    for j in range(n):
        h=len(piv); nz=np.flatnonzero(G[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); G[[i,h]]=G[[h,i]]
        w=G[h]*pow(int(G[h,j]),-1,p)%p
        G=(G-G[:,j,None]*w)%p; G[h]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv))
    Z=np.zeros((n,len(free)),dtype=np.int64)
    if not free: return Z
    Z[free,range(len(free))]=1
    Z[piv,:]=-G[:len(piv),free]
    U=(Z+p//2)%p-p//2
    if not (T@U).any(): return U
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for i in range(K.rows):
        v=list(map(int,K.row(i))); g=math.gcd(*v)
        rows.append([x//g for x in v])
    U=np.array(rows,dtype=np.int64).reshape(-1,n).T
    assert not (T@U).any()
    return U

def atoms(J,U):
    C=ker(B[:,J])
    G,first,inv=np.unique(C,axis=0,return_index=True,return_inverse=True)
    loc={tuple(g):i for i,g in enumerate(G.tolist())}
    assert (0,)*C.shape[1] not in loc
    # Vectorized lookup via packed row bytes.
    lookup={g.tobytes():i for i,g in enumerate(G)}
    sums={}
    for a,g in enumerate(G):
        for b,s in enumerate(G[a:]+g,a):
            c=lookup.get(s.tobytes())
            if c is not None: sums.setdefault(c,[]).append((a,b))
    ids=sorted(set(range(len(G)))-sums.keys()); k=len(ids)
    unit=np.eye(k,dtype=np.int64); base={c:unit[j] for j,c in enumerate(ids)}
    def expand(c):
        if c not in base:
            a,b=sums[c][0]; base[c]=expand(a)+expand(b)
        return base[c]
    F=np.array([expand(i) for i in range(len(G))])
    assert np.array_equal(F@G[ids],G)
    P=A[J[first[ids]]]@U
    assert np.array_equal(F[inv]@P,A[J]@U)
    rows=list(B[:,J]@F[inv])
    for c,ab in sums.items():
        rows.extend(F[c]-F[a]-F[b] for a,b in ab[1:])
    R=np.array(rows)
    R=R[np.any(R,axis=1)]
    if len(R):
        R=R//np.gcd.reduce(abs(R),axis=1)[:,None]
        R*=np.sign(R[np.arange(len(R)),np.argmax(R!=0,axis=1)])[:,None]
        R=np.unique(R,axis=0)
        assert not (R@G[ids]).any() and not (R@P).any()
    return P,R,J[first[ids]]

@lru_cache(maxsize=2048)
def root_types(key):
    Q=np.array(key,dtype=np.int64); d=Q.shape[1]
    if d==2: return (tuple(range(len(Q))),)
    R=Q//np.gcd.reduce(abs(Q),axis=1)[:,None]
    R=R*np.sign(R[np.arange(len(R)),np.argmax(R!=0,axis=1)])[:,None]
    R=np.unique(R,axis=0)
    ii,jj=np.where(~np.eye(len(R),dtype=bool)); b=R[jj]
    z=np.cross(R[ii],b); w=np.cross(b,z)
    L=z@Q.T; M=w@Q.T; N=b@Q.T
    S=[np.where(L!=0,a*L,np.where(M!=0,b*M,c*N))<0
       for a,b,c in itertools.product((-1,1),repeat=3)]
    S.append(np.any(np.cross(R[:,None,:],Q[None,:,:]),axis=2))
    Z=sorted({frozenset(map(int,np.flatnonzero(v))) for v in np.vstack(S)},key=len)
    roots=[]
    for g in Z:
        if not any(h<=g for h in roots): roots.append(g)
    return tuple(tuple(sorted(g)) for g in roots)
vecs={d:np.array([v for v in itertools.product(range(-3,4),repeat=d) if any(v)])
      for d in (2,3)}
def encode(P,T,level):
    k,d=P.shape; top=k*level
    def var(i,t): return int((t-1)*k+i+1)
    cl=[[-var(i,t),var(i,t-1)] for i in range(k) for t in range(2,level+1)]
    Q,inv=np.unique(P,axis=0,return_inverse=True)
    use=np.flatnonzero(np.any(Q,axis=1))
    roots=root_types(tuple(tuple(map(int,x)) for x in Q[use]))
    gs=[]
    for g in roots:
        top+=1; gs.append(top)
        cl.extend([[-top,var(i,1)] for i in np.flatnonzero(np.isin(inv,use[list(g)]))])
    cl.append(gs)
    # A nonnegative solution of T s=0 meets the positive side of a
    # relation iff it meets the negative side. Use both implications.
    for row in T:
        plus=[var(j,1) for j in np.flatnonzero(row>0)]
        minus=[var(j,1) for j in np.flatnonzero(row<0)]
        cl.extend([[-j]+minus for j in plus])
        cl.extend([[-j]+plus for j in minus])
    W=-vecs[d]@P.T
    W=W[np.max(W,axis=1)<=level]; ms=[]
    for w in W:
        top+=1; ms.append(top)
        cl.append([top]+[-var(i,w[i]) for i in np.flatnonzero(w>0)])
    if len(ms)>2:
        cl+=CardEnc.atmost(ms,bound=2,top_id=top,encoding=EncType.seqcounter).clauses
    return cl
def test(P,T,level,limit):
    k,d=P.shape
    with Solver(name='g4',bootstrap_with=encode(P,T,level)) as sol:
        for step in range(limit+1):
            if not sol.solve(): return True,step,None
            v=sol.get_model()
            yes={i for i in v if 0<i<=k*level}
            lo=np.array([sum(j*k+i+1 in yes for j in range(level)) for i in range(k)])
            hi=np.where(lo<level,lo,-1)
            if step==limit: return False,step,('limit',)
            bounds=[(int(l),None if h<0 else int(h)) for l,h in zip(lo,hi)]
            r=len(T)
            if not r: return False,step,('integral box',lo.tolist())
            err=linprog(np.r_[np.zeros(k),np.ones(2*r)],
                        A_eq=np.c_[T,np.eye(r),-np.eye(r)],b_eq=np.zeros(r),
                        bounds=bounds+[(0,None)]*(2*r),method='highs')
            assert err.success
            if err.fun<1e-7:
                x=np.rint(err.x[:k]).astype(np.int64)
                integral=(not (T@x).any() and np.all(x>=lo) and np.all((hi<0)|(x<=hi)))
                return False,step,('integral box' if integral else 'LP box',
                                   x.tolist() if integral else lo.tolist())
            y=rat(err.eqlin.marginals)
            for c in (T.T@y,-T.T@y):
                pos=np.flatnonzero(c>0); neg=np.flatnonzero(c<0)
                if np.any(hi[neg]<0): continue
                debt=-sum(int(c[i])*int(hi[i]) for i in neg)
                if sum(int(c[i])*int(lo[i]) for i in pos)<=debt: continue
                clause=[int(hi[i]*k+i+1) for i in neg]
                for i in sorted(pos,key=lambda j:-int(c[j])*int(lo[j])):
                    if debt<0: break
                    if lo[i]:
                        clause.append(-int((lo[i]-1)*k+i+1))
                        debt-=int(c[i])*int(lo[i])
                assert debt<0 and all((a not in yes if a>0 else -a in yes) for a in clause)
                sol.add_clause(clause)
                break
            else: raise ArithmeticError("unverified separating clause")

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
def cohort(c):
    return [(a,b,d) for a in range(128) for b in range(a,128)
            for d in by.get(c-cs[a]-cs[b],()) if d>=a and (a,b,d)==canon((a,b,d))]

for cv in (18,19):
    co=cohort(cv); hist=Counter(); learnt=Counter(); h=hashlib.sha256(); misses=[]
    last=-1
    for j,t in enumerate(co):
        if time.monotonic()-start>257: break
        J=possible(t)
        U=ker(A[np.setdiff1d(np.arange(84),J)]); d=U.shape[1]
        last=j
        if d not in (2,3):
            hist[d,'outside test']+=1; continue
        P,T,indices=atoms(J,U)
        ok,n,res=test(P,T,1,6)
        learnt[1]+=n; outcome='unit'
        if not ok:
            ok,n,res=test(P,T,2,96); learnt[2]+=n
            outcome='threshold 2' if ok else res[0]
        hist[d,outcome]+=1
        if ok: h.update(bytes(t))
        elif len(misses)<4:
            misses.append((t,res,indices.tolist(),U.tolist()))
        if (j+1)%3000==0:
            print("progress cost",cv,"through",j+1,sorted(hist.items()),
                  "seconds",round(time.monotonic()-start,1),flush=True)
    print("cost",cv,"processed",last+1,"of",len(co),"last mask",co[last] if last>=0 else None,
          "outcomes",sorted(hist.items()),"exact separation clauses",dict(learnt),
          "sha256 certified ordered mask bytes",h.hexdigest(),
          "unresolved atom-box examples (NOT counterexamples)",misses,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if last+1<len(co): break
```
