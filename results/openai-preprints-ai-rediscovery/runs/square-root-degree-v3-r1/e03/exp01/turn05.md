```python
from itertools import product
from math import comb, prod, isqrt, gcd, lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Include absent weight classes and n<7, so that pinning a nonpositive
# singleton never takes us outside the search. No reported 8L<=14 bound used.
r=(2,3,4)
dirs=((1,1,1),r)
N=14
states=sorted((m for m in product(range(N+1),repeat=3) if sum(m)<=N),
              key=lambda m:(sum(m),m))
types=[u for u in product(range(5),repeat=3) if sum(u)<=4]
def cost(u): return sum(x*y*y for x,y in zip(u,r))
def K(n,k,j):
    return sum((-1)**i*comb(k,i)*comb(n-k,j-i)
               for i in range(max(0,j+k-n),min(k,j)+1))
def mult(m,t): return prod(comb(n,k) for n,k in zip(m,t))
def rowK(m,t,u): return prod(K(n,k,j) for n,k,j in zip(m,t,u))

def dual(A,b,c,extra=0):
    # With extra>0 the last extra inequalities can be relaxed by h>=0
    # at objective penalty 1024*h. A certified upper bound still applies
    # to every feasible zero-slack solution.
    B=2**20
    if extra:
        col=np.r_[np.zeros(len(b)-extra,dtype=np.int64),[-1]*extra]
        so=linprog(-np.r_[c,-1024],A_ub=np.column_stack((A,col)),b_ub=b,
                   bounds=[(None,None)]*len(c)+[(0,None)])
    else:
        so=linprog(-c,A_ub=A,b_ub=b,bounds=(None,None))
    assert so.success,so.message
    y=np.rint(B*np.maximum(0,-so.ineqlin.marginals)).astype(np.int64)
    if extra:
        excess=max(0,sum(map(int,y[-extra:]))-1024*B)
        for k in range(1,extra+1):
            t=min(excess,int(y[-k])); y[-k]-=t; excess-=t
        assert sum(map(int,y[-extra:]))<=1024*B
    assert min(y)>=0
    assert (1+int(max(y)))*(1+int(abs(A).max())+int(abs(b).max()))*len(y)<2**60
    return (int(b@y)+8*sum(abs(int(x)) for x in c*B-A.T@y))//B

def aggregate(m,T,O,D,g,ub):
    # Unknown integer B_u = sum of a_S over orbit u, for odd masks.
    # H[t,u] is the sum of chi_S on the input layer t for a FIXED S of type u.
    # The odd part (F(x)-F(-x))/2 belongs to {-8,0,8}, so H B is
    # divisible by 8 entrywise and lies between +/-8 times the layer sizes.
    H=np.array([[rowK(m,u,t) for u in O] for t in T],dtype=np.int64)
    lim=np.array([8*mult(m,t) for t in T],dtype=np.int64)
    sz=[mult(m,u) for u in O]
    def energy(b,k):
        # Exact minimum sum of squares given orbit sum b and step g.
        assert b%g==0
        q,h=divmod(abs(b)//g,sz[k])
        return g*g*(sz[k]*q*q+h*(2*q+1))
    js=[j for j in range(3) if m[j]]
    si=[next(k for k,u in enumerate(O) if u[j] and sum(u)==1) for j in js]
    par=[p for p in product((0,1),repeat=len(js)) if sum(p)%2]
    pi=[par.index(tuple(u[j]%2 for j in js)) for u in O]
    groups=[[k for k,u in enumerate(O) if sum(u)==3 and pi[k]==i]
            for i in range(len(par))]
    # On class-constant inputs there are only 2^(classes-1) independent
    # ternary odd values. Their inverse Walsh transform gives the total B
    # in each parity group. Eliminate one unknown per group with this.
    signs=[(1,)+s for s in product((1,-1),repeat=len(js)-1)]
    corners=[tuple(sum(8*v*prod(e for e,a in zip(s,p) if a)
                       for v,s in zip(vs,signs))//len(signs) for p in par)
             for vs in product((-1,0,1),repeat=len(signs))]
    span=[g*isqrt(64*k//(g*g)) for k in sz]
    b=np.zeros(len(O),dtype=np.int64)
    class Cap(Exception): pass
    visits=0
    def fill(i,rem,E):
        nonlocal visits
        if E>64: return False
        if i==len(groups):
            visits+=1
            if visits>200000: raise Cap()
            w=H@b
            return bool(np.all(w%8==0) and np.all(abs(w)<=lim))
        ks=groups[i]
        def split(j,v,e):
            if e>64: return False
            if j==len(ks):
                return v==0 and fill(i+1,rem,e)
            k=ks[j]
            for z in ([v] if j+1==len(ks) else range(-span[k],span[k]+1,g)):
                if z%g or abs(z)>span[k]: continue
                b[k]=z
                if split(j+1,v-z,e+energy(z,k)): return True
            return False
        return split(0,rem[i],E)
    try:
        for B in product(*(range(m[j]*g,min(ub[0],span[k])+1,g)
                           for j,k in zip(js,si))):
            obj=sum(r[j]*x for j,x in zip(js,B))
            if sum(B)>ub[0] or sum(B)%2 or obj>ub[1] or obj<=isqrt(64*D): continue
            E=sum(energy(x,k) for x,k in zip(B,si))
            if E>64: continue
            for k,x in zip(si,B): b[k]=x
            for d in corners:
                rem=list(d)
                for k,x in zip(si,B): rem[pi[k]]-=x
                if fill(0,rem,E): return "survives"
        return "excluded"
    except Cap:
        return "unfinished"

def structural(m,U):
    # A nonzero isolated singleton forces a dictator.
    for j in range(3):
        if m[j] and sum(m)>1 and not any(u[j] and sum(u)>=2 for u in U):
            return "isolated"
    # If M is class j, every mask with >=3 members of M is a pure triple.
    # A heavy variable z from class k can meet M only in pairs {z,i}.
    # Thus its derivative is b(outside)+sum_{i in M} c_i X_i in {-8,0,8}.
    # Since its mean is nonzero, b is sometimes nonzero, so at most one
    # c_i is nonzero. Fix a fiber where the derivative is nonzero, fixing
    # that partner i if present: the gate there is +/-8 X_z. Every pure
    # M-triple avoiding the partner must consequently vanish globally.
    # On other fibers the remaining M-degree is <=2, with signed singleton
    # sum <=8 (its odd part is linear). Without a partner a positive fraction
    # of fibers have sum zero, so sum_M a_i <8. With a partner at least half
    # have sum zero, so sum_{M\{i}} a_j <=4. Both contradict |M|>=8.
    for j in range(3):
        if m[j]<8 or any(u[j]>=3 and sum(u)!=3 for u in U): continue
        for k in range(3):
            if k!=j and m[k] and not any(u[j] and u[k] and sum(u)>2 for u in U):
                return "derivative"
    return None

bounds={}
stats=Counter()
last=[]
proj=[]
for m in states:
    n=sum(m)
    Uall=[u for u in types if all(x<=y for x,y in zip(u,m))]
    Oall=[u for u in Uall if sum(u)%2]
    T=list(product(*(range(x+1) for x in m)))
    M0=np.array([[rowK(m,t,u) for u in Oall] for t in T],dtype=np.int64)
    E=[sum(mult(m,t)*abs(sum(q*(v-2*k) for q,v,k in zip(w,m,t))) for t in T)
       for w in dirs]
    sub={tuple(x-(j==i) for j,x in enumerate(m)) for i in range(3) if m[i]}
    sub.update(p for h in product((0,1),repeat=3)
               if (p:=tuple(x*y for x,y in zip(m,h)))!=m and any(p))
    bounds[m]={}
    for D in sorted({cost(u) for u in Uall}):
        U=[u for u in Uall if cost(u)<=D]
        ids=[i for i,u in enumerate(Oall) if cost(u)<=D]
        O=[Oall[i] for i in ids]
        test= D*4**n < E[1]**2
        if test: stats[n,"tested"]+=1
        if not O:
            bounds[m][D]=(0,0)
            continue
        J=[next((k for k,u in enumerate(O) if u[j] and sum(u)==1),None) for j in range(3)]
        def row(p,w):
            c=np.zeros(len(O),dtype=np.int64)
            for j,k in enumerate(J):
                if k is not None: c[k]=p[j]*w[j]
            return c
        M=M0[:,ids]
        cuts=[*M,*(-M)]; rhs=[8]*len(cuts)
        for p in sub:
            bs=bounds[p][max(d for d in bounds[p] if d<=D)]
            for w,v in zip(dirs,bs): cuts.append(row(p,w)); rhs.append(v)
        A=np.array(cuts,dtype=np.int64); b=np.array(rhs,dtype=np.int64)
        g=2**(4-max(1,max(sum(u) for u in U)))
        ub=[]
        for i,w in enumerate(dirs):
            step=g*gcd(*(w[j] for j,k in enumerate(J) if k is not None))
            if not i: step=lcm(step,2)
            v=min(8*E[i]//2**n,dual(A,b,row(m,w)))
            ub.append(v//step*step)
        bounds[m][D]=tuple(ub)
        if not test or ub[1]<=isqrt(64*D): continue
        if any(m[j] and k is None for j,k in enumerate(J)) or ub[0]<n*g: continue
        pos=[]
        for j,k in enumerate(J):
            if m[j]:
                c=np.zeros(len(O),dtype=np.int64); c[k]=-1; pos.append(c)
        A1=np.vstack((A,*pos,row(m,dirs[0])))
        b1=np.r_[b,[-g]*len(pos),ub[0]]
        u=dual(A1,b1,row(m,r),len(pos)+1)
        if u<=isqrt(64*D): continue
        stats[n,"to lattice"]+=1
        reason=aggregate(m,T,O,D,g,[ub[0],min(u,ub[1])])
        if reason=="excluded":
            stats[n,"lattice closed"]+=1
        else:
            s=structural(m,U)
            proj.append((m,D,reason,s))
            if s: stats[n,s]+=1
            else: last.append((m,D,reason,ub,u))
print("n tested to_lattice lattice_closed isolated derivative")
for n in range(1,N+1):
    print(n,*(stats[n,s] for s in ("tested","to lattice","lattice closed","isolated","derivative")))
print("structural cases (and any unresolved):",proj)
print("unresolved:",last)
```
