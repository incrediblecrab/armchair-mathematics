```python
import itertools, math, time, hashlib
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

V=[(i,j) for i in range(9) for j in range(9-i)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(p,k):
    u,v=D[k%6]; return p[0]+u,p[1]+v
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[p] for p in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
blocked=[]
for side in ([(i,0) for i in range(1,8)],[(8-i,i) for i in range(1,8)],
             [(0,8-i) for i in range(1,8)]):
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side]
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7: return z.astype(np.int64)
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
    if not T.shape[0]: return np.eye(T.shape[1],dtype=np.int64)
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for i in range(K.rows):
        v=list(map(int,K.row(i))); g=math.gcd(*v)
        rows.append([x//g for x in v])
    return np.array(rows,dtype=np.int64).reshape(-1,T.shape[1]).T

def setup(t):
    J=possible(t)
    U=ker(A[np.setdiff1d(np.arange(84),J)])
    if U.shape[1] not in (2,3): return U.shape[1],None
    C=ker(B[:,J]); G,first=np.unique(C,axis=0,return_index=True)
    loc={tuple(g):i for i,g in enumerate(G.tolist())}
    assert (0,)*C.shape[1] not in loc
    drop=set()
    for a,b in itertools.combinations_with_replacement(G,2):
        i=loc.get(tuple(a+b))
        if i is not None: drop.add(i)
    # Every eliminated form is a sum of two positive forms.
    # A strictly positive balanced vector ensures this recursion is acyclic.
    ids=sorted(set(range(len(G)))-drop)
    T=ker(G[ids].T).T
    P=A[J[first[ids]]]@U
    assert not (T@P).any()
    return U.shape[1],(P,T,J[first[ids]],U)

def root_boxes(P):
    k,d=P.shape; R=P[np.any(P,axis=1)]
    R=R//np.gcd.reduce(abs(R),axis=1)[:,None]
    R=R*np.sign(R[np.arange(len(R)),np.argmax(R!=0,axis=1)])[:,None]
    R=np.unique(R,axis=0)
    if d==2: return [('line',np.any(P,axis=1).astype(int))]
    ii,jj=np.where(~np.eye(len(R),dtype=bool)); b=R[jj]
    z=np.cross(R[ii],b); w=np.cross(b,z)
    L=z@P.T; M=w@P.T; N=b@P.T
    F=np.unique(np.vstack([np.where(L!=0,a*L,np.where(M!=0,b*M,c*N))<0
                          for a,b,c in itertools.product((-1,1),repeat=3)]),axis=0)
    G=np.unique(np.any(np.cross(R[:,None,:],P[None,:,:]),axis=2),axis=0)
    return [('span',s.astype(int)) for s in F]+[('line',s.astype(int)) for s in G]

def certify(t,node_limit=5000):
    d,data=setup(t)
    if data is None: return d,(),{},None
    P,T,J,U=data; k=len(P); r=len(T); stat=Counter()
    v=np.array([u for u in itertools.product(range(-3,4),repeat=d) if any(u)])
    W=np.maximum(0,-v@P.T)
    cuts=[]; incomplete=[]; first=None
    def brief(m): return [(int(J[j]),int(m[j])) for j in np.flatnonzero(m)]
    def walk(l,h):
        nonlocal first
        stat['boxes']+=1
        if stat['boxes']>node_limit: return False
        for c in cuts:
            if np.all(c<=l): stat['reuse']+=1; return True
        guaranteed=np.flatnonzero(np.all(W<=l,axis=1))
        if len(guaranteed)>=3:
            cuts.append(np.max(W[guaranteed[:3]],axis=0)); stat['unit']+=1
            return True
        bounds=[(int(a),None if b<0 else int(b)) for a,b in zip(l,h)]
        opt=linprog(np.ones(k),A_eq=T if r else None,b_eq=np.zeros(r) if r else None,
                    bounds=bounds,method='highs')
        if opt.status==2:
            # Verify separation of the entire box from T s=0 over Q.
            err=linprog(np.r_[np.zeros(k),np.ones(2*r)],
                        A_eq=np.c_[T,np.eye(r),-np.eye(r)],b_eq=np.zeros(r),
                        bounds=bounds+[(0,None)]*(2*r),method='highs')
            assert err.success
            y=rat(err.eqlin.marginals)
            for w in (T.T@y,-T.T@y):
                neg=w<0
                if np.any(neg&(h<0)): continue
                if sum(int(a)*int(b) for a,b in zip(w,np.where(neg,h,l)))>0: break
            else: raise ArithmeticError("unverified infeasibility")
            stat['farkas']+=1; return True
        assert opt.success,opt.message
        s=opt.x
        ok=np.flatnonzero(np.all(W<=s+1e-7,axis=1))
        if len(ok)>=3:
            # Prefer cuts with few undecided coordinates. The branches
            # partition the complement of the certified four-hive orthant.
            c=l.copy()
            picked=list(guaranteed)
            pool=list(set(map(int,ok))-set(picked))
            while len(picked)<3:
                j=min(pool,key=lambda z:(np.count_nonzero(W[z]>c),
                                          np.maximum(0,W[z]-c).sum(),z))
                picked.append(j); pool.remove(j); c=np.maximum(c,W[j])
            c=np.max(W[picked],axis=0); cuts.append(c)
            stat['cut']+=1
            rest=l.copy()
            for j in np.flatnonzero(c>l):
                upper=h.copy()
                upper[j]=c[j]-1 if h[j]<0 else min(h[j],c[j]-1)
                if not walk(rest,upper): return False
                rest=rest.copy(); rest[j]=c[j]
            return True
        frac=abs(s-np.rint(s))
        if max(frac)>1e-7:
            j=int(np.argmax(frac)); a=int(math.floor(s[j]))
            assert l[j]<=a and (h[j]<0 or a<h[j])
            hh=h.copy(); hh[j]=a
            ll=l.copy(); ll[j]=a+1
            stat['integer_split']+=1
            return walk(l,hh) and walk(ll,h)
        s=np.rint(s).astype(np.int64)
        assert not (T@s).any() and np.all(s>=l) and np.all((h<0)|(s<=h))
        stat['survivor']+=1
        if first is None: first=(brief(s),[tuple(map(int,u)) for u in v[ok]],
                                  U.tolist())
        return False
    roots=root_boxes(P); done=Counter()
    for group,l in roots:
        if stat['boxes']>node_limit: break
        if walk(l,np.full(k,-1)): done[group]+=1
        else: incomplete.append((group,brief(l)))
    return d,(k,len(T),dict(Counter(g for g,l in roots)),dict(done)),dict(stat),first

tests=[(2,47,127),(2,55,127),(2,59,127),(2,31,127),
       (6,83,78),(4,103,103)]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
co=[(a,b,c) for a in range(128) for b in range(a,128)
    for c in by.get(18-cs[a]-cs[b],()) if c>=a and (a,b,c)==canon((a,b,c))]
rng=np.random.default_rng(20261202)
tests += [co[i] for i in rng.permutation(len(co))[:1500] if co[i] not in tests]
start=time.monotonic(); hist=Counter(); stat=Counter(); shown=0; completed=[]
for j,t in enumerate(tests):
    if time.monotonic()-start>235: break
    d,z,s,f=certify(t)
    if not z: hist[d,'skipped']+=1; continue
    complete=z[2]==z[3]
    hist[d,str(complete)]+=1; stat.update(s)
    if complete: completed.append(t)
    if j<10 or (not complete and shown<4):
        print("wall",t,"dimension",d,"atoms,equations,root counts,certified",z,
              "nodes",s,"survivor",f,flush=True)
        if not complete: shown+=1
print("processed",sum(hist.values()),"histogram",sorted(hist.items()),
      "node certificates",dict(stat),"seconds",round(time.monotonic()-start,1),
      "ordered complete list sha256",hashlib.sha256(repr(completed).encode()).hexdigest())
```
