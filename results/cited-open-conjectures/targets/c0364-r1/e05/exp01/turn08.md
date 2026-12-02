```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
ix={z:k for k,z in enumerate(V)}
I=[z for z in V if min(*z,8-sum(z))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(z,k):
    a,b=D[k%6]; return z[0]+a,z[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[z] for z in I]]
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
    Z[free,range(len(free))]=1; Z[piv,:]=-G[:len(piv),free]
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
    loc={g.tobytes():i for i,g in enumerate(G)}
    sums={}
    for a,g in enumerate(G):
        for b,s in enumerate(G[a:]+g,a):
            c=loc.get(s.tobytes())
            if c is not None: sums.setdefault(c,(a,b))
    ids=sorted(set(range(len(G)))-sums.keys()); k=len(ids)
    unit=np.eye(k,dtype=np.int64); base={c:unit[j] for j,c in enumerate(ids)}
    def expand(c):
        if c not in base:
            a,b=sums[c]; base[c]=expand(a)+expand(b)
        return base[c]
    F=np.array([expand(i) for i in range(len(G))])
    P=A[J[first[ids]]]@U
    assert np.array_equal(F@G[ids],G) and np.array_equal(F[inv]@P,A[J]@U)
    T=B[:,J]@F[inv]
    assert not (T@G[ids]).any() and not (T@P).any()
    return P,T

def primitive(v,eq=False):
    a=tuple(map(int,v))
    g=math.gcd(*a)
    if not g: return None
    if eq and next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)

def project(P,T):
    # Eliminate constant atoms; inequalities are stored in the form r*s>=0.
    k=len(P); fixed=set(map(int,np.flatnonzero(~P.any(axis=1))))
    eq={p for v in T if (p:=primitive(v,True)) is not None}
    ge={tuple(int(h==j) for h in range(k)) for j in fixed}
    while fixed:
        opts=[]
        for j in fixed:
            rows=[r for r in eq if r[j]]
            if rows:
                a=min(rows,key=lambda r:(sum(x!=0 for x in r),abs(r[j]),r))
                opts.append((0,len(rows)+sum(r[j]!=0 for r in ge),j,a))
            else:
                opts.append((1,sum(r[j]>0 for r in ge)*sum(r[j]<0 for r in ge),j,()))
        mode,_,j,a=min(opts); fixed.remove(j)
        if mode==0:
            s=1 if a[j]>0 else -1
            def subst(r):
                return [abs(a[j])*x-s*r[j]*y for x,y in zip(r,a)]
            eq={v for r in eq if (v:=primitive(subst(r),True)) is not None}
            ge={v for r in ge if (v:=primitive(subst(r))) is not None}
        else:
            pos=[r for r in ge if r[j]>0]; neg=[r for r in ge if r[j]<0]
            ge={r for r in ge if not r[j]}
            for r in pos:
                for s in neg:
                    v=primitive([-s[j]*x+r[j]*y for x,y in zip(r,s)])
                    if v is not None: ge.add(v)
        ge={r for r in ge if min(r)<0 or any(r[h] for h in fixed)}
    use=np.flatnonzero(P.any(axis=1))
    take=lambda r: tuple(r[j] for j in use)
    rows={take(r) for r in ge if min(r)<0}
    for r in eq:
        a=take(r); rows.add(a); rows.add(tuple(-x for x in a))
    P=P[use]
    rows={r for r in rows if any(r)}
    assert all(min(r)<0 and max(r)>0 for r in rows)
    # Dropping some necessary conditions later is safe, but none of these
    # projected forms assumes an interior anchor or strict boundary gaps.
    return P,rows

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
@lru_cache(None)
def relation(n,p,L):
    # sum(n_i * x_i) <= sum(p_j * y_j). For each finite upper
    # bound on y, forbid every minimal lower bound on x exceeding it.
    if L**len(p)*(L+1)**len(n)>180000: return ()
    out=[]
    for up in itertools.product(range(L),repeat=len(p)):
        limit=sum(a*b for a,b in zip(p,up))
        for lo in itertools.product(range(L+1),repeat=len(n)):
            excess=sum(a*b for a,b in zip(n,lo))-limit
            if excess<=0 or any(v and a<excess for v,a in zip(lo,n)): continue
            out.append((tuple((i,v) for i,v in enumerate(lo) if v),
                        tuple(v+1 for v in up)))
    return tuple(out)
def build(P,L):
    k,d=P.shape; top=k*L
    var=lambda i,h:int((h-1)*k+i+1)
    cl=[[-var(i,h),var(i,h-1)] for i in range(k) for h in range(2,L+1)]
    Q,inv=np.unique(P,axis=0,return_inverse=True)
    gs=[]
    for g in root_types(tuple(tuple(map(int,x)) for x in Q)):
        top+=1; gs.append(top)
        cl.extend([[-top,var(i,1)] for i in np.flatnonzero(np.isin(inv,g))])
    cl.append(gs)
    W=-vecs[d]@P.T; ms=[]
    for w in W[np.max(W,axis=1)<=L]:
        top+=1; ms.append(top)
        cl.append([top]+[-var(i,w[i]) for i in np.flatnonzero(w>0)])
    if len(ms)>2:
        cl+=CardEnc.atmost(ms,bound=2,top_id=top,encoding=EncType.seqcounter).clauses
    return cl
def rowclauses(r,L):
    k=len(r); var=lambda i,h:int((h-1)*k+i+1)
    n=sorted((int(-a),i) for i,a in enumerate(r) if a<0)
    p=sorted((int(a),i) for i,a in enumerate(r) if a>0)
    for lower,upper in relation(tuple(z[0] for z in n),tuple(z[0] for z in p),L):
        yield ([-var(n[i][1],h) for i,h in lower]+
               [var(z[1],h) for z,h in zip(p,upper)])
def strengthen(rows):
    # A nonnegative combination is again necessary. Cancel one shared
    # coordinate, retaining short consequences only.
    add=set()
    for r,s in itertools.combinations(rows,2):
        for j,(a,b) in enumerate(zip(r,s)):
            if a*b>=0: continue
            v=primitive([abs(b)*x+abs(a)*y for x,y in zip(r,s)])
            if v and min(v)<0 and sum(x!=0 for x in v)<=5: add.add(v)
    return add-rows

def test(P,rows):
    L=2; k=len(P)
    def learn(sol,rs):
        for r in rs:
            for c in rowclauses(r,L): sol.add_clause(c)
    with Solver(name='g4',bootstrap_with=build(P,L)) as sol:
        learn(sol,rows)
        if not sol.solve(): return 'projected',0
        extra=strengthen(rows)
        learn(sol,extra)
        if not sol.solve(): return 'short consequences',0
        allrows=sorted(rows|extra); G=np.array(allrows,dtype=np.int64)
        if not len(G): return 'box',0
        # Farkas separation for an actual SAT threshold box. Install
        # all cheap threshold consequences of the same separating row.
        for step in range(40):
            yes={z for z in sol.get_model() if 0<z<=L*k}
            lo=np.array([sum(j*k+i+1 in yes for j in range(L)) for i in range(k)])
            hi=np.where(lo<L,lo,-1)
            opt=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[-G,-np.ones(len(G))],
                        b_ub=np.zeros(len(G)),bounds=[(int(l),None if h<0 else int(h))
                        for l,h in zip(lo,hi)]+[(0,None)],method='highs')
            assert opt.success
            if opt.fun<1e-7: return 'box',step
            y=rat(-opt.ineqlin.marginals); assert min(y)>=0
            c=primitive(y@G)
            pos=[i for i,x in enumerate(c) if x>0]
            neg=[i for i,x in enumerate(c) if x<0]
            assert all(hi[i]>=0 for i in pos)
            mx=sum(c[i]*int(hi[i]) for i in pos)+sum(c[i]*int(lo[i]) for i in neg)
            assert mx<0
            clause=[int(hi[i]*k+i+1) for i in pos]+[
                -int((lo[i]-1)*k+i+1) for i in neg if lo[i]]
            sol.add_clause(clause)
            if sum(x!=0 for x in c)<=6 and c not in rows and c not in extra:
                learn(sol,[c]); extra.add(c)
            if not sol.solve(): return 'separation',step+1
        return 'limit',40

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

co=cohort(18); hist=Counter(); digest=hashlib.sha256(); misses=[]; cache={}
for j,t in enumerate(co):
    if time.monotonic()-start>252: break
    J=possible(t); U=ker(A[np.setdiff1d(np.arange(84),J)]); d=U.shape[1]
    if d!=3: hist[d,'outside test']+=1; continue
    P,T=atoms(J,U); P,rs=project(P,T)
    # Canonicalize simple coordinate permutations of the atoms before
    # looking up an already checked problem; no approximate matching.
    order=sorted(range(len(P)),key=lambda i:(tuple(P[i]),sorted(r[i] for r in rs)))
    P=P[order]; rs={tuple(r[i] for i in order) for r in rs}
    key=(tuple(map(tuple,P.tolist())),tuple(sorted(rs)))
    if key not in cache: cache[key]=test(P,rs)
    outcome,steps=cache[key]; hist[d,outcome]+=1
    if outcome not in ('box','limit'): digest.update(bytes(t))
    elif len(misses)<6: misses.append((t,key,outcome))
    if j<12:
        print("wall",t,"moving atoms",len(P),"necessary inequalities",len(rs),
              "result",outcome,steps,flush=True)
    if (j+1)%4000==0:
        print("through",j+1,"distinct exact systems",len(cache),
              "outcomes",sorted(hist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
print("processed prefix",sum(hist.values()),"of",len(co),"histogram",sorted(hist.items()),
      "different systems",len(cache),"certified mask digest",digest.hexdigest(),
      "first unresolved",misses[:2],"seconds",round(time.monotonic()-start,1))
```
