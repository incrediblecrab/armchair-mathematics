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
def primitive(v,eq=False):
    a=tuple(map(int,v)); g=math.gcd(*a)
    if not g: return None
    if eq and next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)
def projected_atoms(J,U):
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
    fixed=set(map(int,np.flatnonzero(~P.any(axis=1))))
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
    use=np.flatnonzero(P.any(axis=1)); take=lambda r:tuple(r[j] for j in use)
    rows={take(r) for r in ge if min(r)<0}
    for r in eq:
        a=take(r); rows.add(a); rows.add(tuple(-x for x in a))
    P=P[use]; rows={r for r in rows if any(r)}
    order=sorted(range(len(P)),key=lambda i:(tuple(P[i]),sorted(r[i] for r in rows)))
    return P[order],{tuple(r[i] for i in order) for r in rows}

@lru_cache(None)
def relation(n,p,L):
    if L**len(p)*(L+1)**len(n)>150000: return ()
    out=[]
    for up in itertools.product(range(L),repeat=len(p)):
        limit=sum(a*b for a,b in zip(p,up))
        for lo in itertools.product(range(L+1),repeat=len(n)):
            e=sum(a*b for a,b in zip(n,lo))-limit
            if e>0 and not any(v and a<e for v,a in zip(lo,n)):
                out.append((tuple((i,v) for i,v in enumerate(lo) if v),
                            tuple(v+1 for v in up)))
    return tuple(out)
def rowclauses(r,L):
    k=len(r); var=lambda i,h:int((h-1)*k+i+1)
    n=sorted((int(-a),i) for i,a in enumerate(r) if a<0)
    p=sorted((int(a),i) for i,a in enumerate(r) if a>0)
    for lower,upper in relation(tuple(z[0] for z in n),tuple(z[0] for z in p),L):
        yield ([-var(n[i][1],h) for i,h in lower]+
               [var(z[1],h) for z,h in zip(p,upper)])
def strengthen(rows):
    add=set()
    for r,s in itertools.combinations(rows,2):
        for j,(a,b) in enumerate(zip(r,s)):
            if a*b>=0: continue
            v=primitive([abs(b)*x+abs(a)*y for x,y in zip(r,s)])
            if v and min(v)<0 and sum(x!=0 for x in v)<=5: add.add(v)
    return add-rows

# Full-dimensional tangent cones cannot have a positive circuit of
# active nonconstant normals. Group positively parallel normals so
# that one circuit clause handles all choices among duplicate rows.
@lru_cache(maxsize=2048)
def short_circuits(key):
    R=np.array(key); k=len(R); table={}; cuts=set()
    for i in range(k):
        a=tuple(R[i]); table.setdefault(a,[]).append((i,))
        for j in range(i+1,k):
            for u,v in ((1,1),(1,2),(2,1)):
                w=primitive(u*R[i]+v*R[j])
                if w is None: cuts.add((i,j))
                else: table.setdefault(w,[]).append((i,j))
    for a,subs in table.items():
        b=tuple(-z for z in a)
        if a>=b: continue
        for s in subs:
            for t in table.get(b,()):
                cuts.add(tuple(sorted(set(s+t))))
    out=[]
    for c in sorted(cuts,key=lambda x:(len(x),x)):
        S=set(c)
        if not any(set(h)<=S for h in out): out.append(c)
    return out

vec=np.array([v for v in itertools.product(range(-2,3),repeat=4) if any(v)])
up=np.array([next(int(x) for x in v if x)!=0 and next(int(x) for x in v if x)>0 for v in vec])
def test(P,rows):
    k,d=P.shape; L=2; top=k*L
    var=lambda i,h:int((h-1)*k+i+1)
    cl=[[-var(i,2),var(i,1)] for i in range(k)]
    R,inv=np.unique(P//np.gcd.reduce(abs(P),axis=1)[:,None],axis=0,return_inverse=True)
    gv=[]
    for j in range(len(R)):
        top+=1; gv.append(top)
        # gv[j] means every slack with this oriented normal is positive.
        jj=np.flatnonzero(inv==j)
        for i in jj: cl.append([-top,var(i,1)])
        cl.append([top]+[-var(i,1) for i in jj])
    for c in short_circuits(tuple(map(tuple,R.tolist()))):
        cl.append([gv[i] for i in c])
    W=-vec@P.T; ms=[]
    for h in np.flatnonzero(np.max(W,axis=1)<=L):
        w=W[h]; lits=[-var(i,w[i]) for i in np.flatnonzero(w>0)]
        if up[h]:
            cl.append(lits)  # lexicographically maximal integral anchor
        else:
            top+=1; ms.append(top); cl.append(lits+[top])
    if len(ms)>2:
        cl+=CardEnc.atmost(ms,bound=2,top_id=top,encoding=EncType.seqcounter).clauses
    def learn(solver,rs):
        for r in rs:
            for c in rowclauses(r,L): solver.add_clause(c)
    with Solver(name='g4',bootstrap_with=cl) as sol:
        learn(sol,rows)
        if not sol.solve(): return 'projected',0
        extra=strengthen(rows); learn(sol,extra)
        if not sol.solve(): return 'short consequences',0
        G=np.array(sorted(rows|extra),dtype=np.int64)
        for step in range(36):
            yes={z for z in sol.get_model() if z>0}
            act=np.array([i for i,g in enumerate(gv) if g not in yes],dtype=int)
            if len(act):
                M=R[act].T
                circ=linprog(np.zeros(len(act)),A_eq=np.vstack((M,np.ones(len(act)))),
                             b_eq=np.r_[np.zeros(d),1],bounds=(0,None),method='highs')
                if circ.success:
                    y=rat(circ.x)
                    assert min(y)>=0 and max(y)>0 and not (M@y).any()
                    sol.add_clause([gv[i] for i in act[y>0]])
                    if not sol.solve(): return 'learned',step+1
                    continue
                assert circ.status==2
            lo=np.array([int(i+1 in yes)+int(k+i+1 in yes) for i in range(k)])
            hi=np.where(lo<2,lo,-1)
            if not len(G): return 'box',step
            opt=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[-G,-np.ones(len(G))],
                        b_ub=np.zeros(len(G)),bounds=[(int(l),None if h<0 else int(h))
                        for l,h in zip(lo,hi)]+[(0,None)],method='highs')
            assert opt.success
            if opt.fun<1e-7: return 'box',step
            y=rat(-opt.ineqlin.marginals); assert min(y)>=0
            c=primitive(y@G)
            pos=[i for i,x in enumerate(c) if x>0]; neg=[i for i,x in enumerate(c) if x<0]
            assert all(hi[i]>=0 for i in pos)
            assert sum(c[i]*int(hi[i]) for i in pos)+sum(c[i]*int(lo[i]) for i in neg)<0
            sol.add_clause([var(i,hi[i]+1) for i in pos]+[-var(i,lo[i]) for i in neg if lo[i]])
            if sum(x!=0 for x in c)<=6 and c not in extra:
                learn(sol,[c]); extra.add(c)
            if not sol.solve(): return 'learned',step+1
        return 'limit',36

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
co=[(a,b,d) for a in range(128) for b in range(a,128)
    for d in by.get(17-cs[a]-cs[b],()) if d>=a and (a,b,d)==canon((a,b,d))]
hist=Counter(); digest=hashlib.sha256(); misses=[]; cache={}; last=-1
for j,t in enumerate(co):
    if time.monotonic()-start>258: break
    last=j
    J=possible(t); U=ker(A[np.setdiff1d(np.arange(84),J)]); d=U.shape[1]
    if d!=4: hist[d,'outside test']+=1; continue
    P,rows=projected_atoms(J,U)
    key=(tuple(map(tuple,P.tolist())),tuple(sorted(rows)))
    if key not in cache: cache[key]=test(P,rows)
    outcome,steps=cache[key]; hist[d,outcome]+=1
    if outcome not in ('box','limit'): digest.update(bytes(t))
    elif len(misses)<4: misses.append((t,outcome,steps))
    if j<8 or (j+1)%3000==0:
        print("through",j+1,"mask",t,"moving atoms",len(P),"result",outcome,steps,
              "histogram",sorted(hist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
print("cost 17; full span relative to four-dimensional wall only; processed",last+1,
      "of",len(co),"histogram",sorted(hist.items()),"systems",len(cache),
      "ordered certified-mask SHA256",digest.hexdigest(),"first unresolved boxes",misses,
      "seconds",round(time.monotonic()-start,1))
```
