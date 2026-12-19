```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Target the large remaining m=6 shard: every line has b<=3.
# At each point and each *fixed* seven-line star, introduce a separate
# distribution of legal pile contents for each of the seven labels.
# t*y[H,t] units of piles must participate in a move of size t.
# A participating pile labeled i can only serve H containing i, and
# the multisets served by a single pile have total size at most Q.
def mask(s):return sum(1<<(int(c)-1) for c in s)
def sub(s,t):return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quad)})
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in p+L+H} for f in permutations(range(8))
     if {image(s,f) for s in quad}==quad]
orbit={s:min(f[s] for f in aut) for s in p+L+H}
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def name(s):return ''.join(str(i+1) for i in range(8) if s>>i&1)
def parts(cap,top):
    def rec(m,arr,rem):
        if m==0:
            yield tuple(arr);return
        for n in range(rem//m+1):
            arr[m]=n
            yield from rec(m-1,arr,rem-n*m)
    return list(rec(top,[0]*(top+1),cap))
parts0={(Q,m):parts(Q,m) for Q in range(14) for m in range(7)}
directions=[(0,1),(1,12),(1,9),(1,15),(1,7),(1,18)]
scale=12000

def profile(q):
    ed=[i for i in L if i&q];B=[h for h in H if h&q]
    I=[[i for i,e in enumerate(ed) if sub(e,h)] for h in B]
    J=[[j for j,s in enumerate(I) if i in s] for i in range(7)]
    stab=[tuple(ed.index(f[e]) for e in ed) for f in aut if f[q]==q]
    seen=set()
    def gen(b):
        i=len(b)
        if i==7:
            if b not in seen:
                seen.update(tuple(b[j] for j in g) for g in stab)
                yield b
            return
        ub=min([3,13-sum(b)]+[6-sum(b[a] for a in I[j] if a<i) for j in J[i]])
        for t in range(ub+1):yield from gen(b+(t,))
    yield from ((ed,B,I,J,b) for b in gen(()))

def local(q,ed,B,I,J,b):
    Q=13-sum(b);n=len(B)
    d=[sum(b[i] for i in s) for s in I];U=[min(Q,6-c) for c in d]
    # Use direct incidence allocations and per-label pile knapsacks,
    # including capacities spent by other positions on the same label.
    top=max(U);upper=[];rows=[];cols=[];ds=[];rhs=[]
    def var(ub):
        upper.append(ub);return len(upper)-1
    def add(terms,cap):
        r=len(rhs);rhs.append(cap)
        for j,w in terms:
            if w:rows.append(r);cols.append(j);ds.append(w)
    Y={(j,t):var(1) for j in range(n) for t in range(1,U[j]+1)}
    Z=[var(Q) for i in range(7)]
    add([(v,1) for v in Z],Q)
    for j in range(n):add([(Y[j,t],1) for t in range(1,U[j]+1)],1)
    for i in range(7):
        add([(Y[j,t],t) for j in J[i] for t in range(1,U[j]+1)],Q)
    A={}
    for (j,t),y in Y.items():
        vs=[]
        for i in I[j]:
            A[i,j,t]=var(t);vs.append((A[i,j,t],-1))
        add([(y,t)]+vs,0)
    for i in range(7):
        for j in J[i]:
            add([(A[i,j,t],1) for t in range(1,U[j]+1)]+[(Z[i],-1)],0)
        # Every admissible type-frequency inequality is valid labelwise.
        # Rank a multiset by g(t), and compute the exact best knapsack
        # on this label; one move from each incident plane at most.
        funcs={tuple((t//u) for t in range(top+1)) for u in range(1,top+1)}
        funcs.update(tuple(max(0,t-a) for t in range(top+1)) for a in range(1,top))
        funcs.update(tuple(int(t==a) for t in range(top+1)) for a in range(1,top+1))
        for g in funcs:
            dp=[0]*(Q+1)
            for j in J[i]:
                dp=[max([dp[x]]+[dp[x-t]+g[t] for t in range(1,min(x,U[j])+1)]) for x in range(Q+1)]
            add([(A[i,j,t],g[t]) for j in J[i] for t in range(1,U[j]+1)]+[(Z[i],-dp[Q])],0)
    # Convex hull of all aggregate legal configurations of a single pile.
    types=[a for a in parts0[Q,top] if sum(a) and not any(
           a[t]>sum(u>=t for u in U) for t in range(1,top+1))]
    z=[var(Q) for a in types];add([(v,1) for v in z],Q)
    for t in range(1,top+1):
        add([(y,t) for (j,s),y in Y.items() if s==t]+[(v,-a[t]) for a,v in zip(types,z)],0)
    if top:
        big=(Q-1)*(Q-2)
        sat=Q*Q-Q*((Q+top-1)//top)
        score=min(max(big,sat),big+2*(top-1))
        add([(y,t*(t-1)) for (j,t),y in Y.items()],score)
    A=coo_matrix((np.array(ds,dtype=np.int64),(rows,cols)),shape=(len(rhs),len(upper))).tocsr()
    rhs=np.array(rhs,dtype=np.int64);upper=np.array(upper,dtype=np.int64)
    ret=[]
    for u,v in directions:
        # 12 times the assigned local part of u*V-v*P, omitting the
        # global constants 2197u-220v. Plane split 1/|H|, line split 1/2.
        def plane(j,c):return (12//B[j].bit_count())*(v*C3(c)-u*c**3)
        w=[6*(3*u*t*t-v*C2(t)) for t in b]
        base=sum(plane(j,c) for j,c in enumerate(d))
        for i,t in enumerate(b):
            k=len(J[i])-1
            base+=6*((k*u*t**3)-(k*v*C3(t))-v*C2(t)) - Q*w[i]
        cost=np.zeros(len(upper),dtype=np.int64)
        for (j,t),y in Y.items():cost[y]=plane(j,d[j]+t)-plane(j,d[j])+t*sum(w[i] for i in I[j])
        if max(cost,default=0)<=0:ret.append(scale*base);continue
        r=linprog(-cost,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs")
        assert r.success
        z=np.maximum(0,np.rint(-scale*r.ineqlin.marginals)).astype(np.int64)
        rem=np.maximum(0,scale*cost-np.asarray(z@A).ravel())
        ret.append(scale*base+int(z@rhs+rem@upper))
    return ret

tic=monotonic();D=[];entries=[]
for q in (1,2):
    K=[]
    for ed,B,I,J,b in profile(q):
        ret=local(q,ed,B,I,J,b)
        K.append((b,ret))
    entries.append((q,ed,K))
    print("q",name(q),"star orbits",len(K),"largest scaled value/direction",
          [max(v[j] for b,v in K) for j in range(len(directions))],"seconds",round(monotonic()-tic,1),flush=True)

# Global consistency: for each line orbit and positive height, its
# incidences at its two point orbits must occur in the correct ratio.
# Also constrain disjoint all-line matchings by sum<=13. With b<=3 the
# latter is automatic. Each point orbit has four elements.
cols=[];ce=[];eqrhs=[4,4];oL=sorted({orbit[i] for i in L})
mixed=[i for i in oL if len({orbit[q] for q in p if q&i})==2]
ce=[[int(g==a) for g,(_,ed,K) in enumerate(entries) for b,v in K] for a in (0,1)]
for ell in mixed:
    for t in (1,2,3):
        ce.append([(-1 if g else 1)*sum(orbit[i]==ell and z==t for i,z in zip(ed,b))
                   for g,(_,ed,K) in enumerate(entries) for b,v in K])
        eqrhs.append(0)
ce=np.array(ce,dtype=np.int64);br=np.array(eqrhs,dtype=np.int64)
for j,(u,v) in enumerate(directions):
    c=np.array([ret[j] for _,ed,K in entries for b,ret in K],dtype=np.int64)
    r=linprog(-c,A_eq=ce,b_eq=br,bounds=(0,None),method="highs")
    assert r.success
    z=np.rint(-r.eqlin.marginals).astype(np.int64)
    rem=np.maximum(0,c-z@ce)
    exact=int(z@br)+sum(4*int(rem.sum()) for _ in range(1))
    # Stronger exact dual repair: add maximum residual within each
    # point orbit to its normalization multiplier.
    at=0
    for g,(_,ed,K) in enumerate(entries):
        z[g]+=int(rem[at:at+len(K)].max());at+=len(K)
    assert np.all(z@ce>=c)
    bound=int(z@br)+12*scale*(2197*u-220*v)
    from fractions import Fraction
    print("u,v",(u,v),"certified upper uV-vP",Fraction(bound,12*scale),
          "needed",u+v,"active point profiles",
          [(name(q),[(b,round(float(x),3)) for (b,_),x in zip(K,r.x[sum(len(a[2]) for a in entries[:g]):]) if x>1e-6][:5])
           for g,(q,ed,K) in enumerate(entries)],flush=True)
```
