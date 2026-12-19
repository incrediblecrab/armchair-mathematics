```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[v]="1"
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from math import lcm,gcd
from functools import reduce
import random,time
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
rng=random.Random(26103076)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def edge(u,v): return (min(u,v),max(u,v))
core=sorted({edge(i,(i+1)%6) for i in range(6)}|
            {edge(i,p) for i in range(6) for p in (6,7)})
mid={e:8+i for i,e in enumerate(core)}
edges={edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        f=(p,i,(i+1)%6)
        edges.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(f,2)),2))
E=sorted(edges); idx={e:i for i,e in enumerate(E)}
ALL=(1<<72)-1; V=(1<<26)-1
def adj(m):
    A=[0]*26
    for i in bits(m):
        u,v=E[i]; A[u]|=1<<v; A[v]|=1<<u
    return A
N=adj(ALL)
C={3:[],4:[],5:[]}
def cycles(P,m):
    a,b=P[0],P[-1]
    if len(P)>=3 and P[1]<b and N[a]>>b&1:
        C[len(P)].append(m|1<<idx[edge(a,b)])
    if len(P)<5:
        for c in bits(N[b]&~((1<<(a+1))-1)):
            if c not in P: cycles(P+(c,),m|1<<idx[edge(b,c)])
for a in range(26): cycles((a,),0)
assert len(C[3])==48 and len(C[5])==168

def independent_k(A,k):
    def rec(P,t,k):
        if not k:
            yield t; return
        while P.bit_count()>=k:
            b=P&-P; P^=b
            yield from rec(P&~A[b.bit_length()-1],t|b,k-1)
    return rec(V,0,k)

def descendants(root):
    assert not any(c&root==c for c in C[3]+C[5])
    A=adj(root)
    assert next(independent_k(A,12),None) is None
    K=0
    for t in independent_k(A,11):
        for v in bits(V^t):
            x=A[v]&t
            if x and x&(x-1)==0: K|=1<<idx[edge(v,x.bit_length()-1)]
    # For every twelve-set independent on mandatory edges, the remaining
    # unit edges must hit at least one of its internal host edges.
    cuts=set()
    for t in independent_k(adj(K),12):
        c=sum(1<<idx[(a,b)] for a,b in combinations(bits(t),2) if (a,b) in idx)&root
        assert c and not c&K
        cuts.add(c)
    minimal=[]
    for c in sorted(cuts,key=int.bit_count):
        if all(z&c!=z for z in minimal): minimal.append(c)
    opt=root^K; s=opt; out=[]
    while True:
        if all(s&c!=c for c in minimal): out.append(root^s)
        if not s: break
        s=(s-1)&opt
    return out

def choices(m):
    miss=ALL^m; lo=hi=0; exc=[]
    for c in C[3]:
        t=c&miss
        if t.bit_count()==1: lo|=t
        if t.bit_count()==2: exc.append(t)
    for c in C[4]:
        t=c&miss
        if t.bit_count()==1: hi|=t
    for t in exc:
        assert t&lo!=t
        if t&lo: hi|=t&~lo
    assert not lo&hi
    free=miss&~(lo|hi)
    exc=[t for t in exc if t&free==t]
    s=free
    while True:
        if all(s&t!=t for t in exc): yield s|lo
        if not s: return
        s=(s-1)&free

def data(m):
    A=adj(m); I=[]
    def visit(t,p):
        I.append(t)
        while p:
            b=p&-p; p^=b
            visit(t|b,p&~A[b.bit_length()-1])
    visit(0,V)
    raw=np.array(I,dtype=np.int64)
    D=((raw[:,None]>>np.arange(26))&1).astype(np.int8)
    sizes=D.sum(axis=1)
    assert sizes.max()==11
    miss=list(bits(ALL^m))
    u,v=np.array([E[i] for i in miss]).T
    D=np.ascontiguousarray(np.column_stack((D,D[:,u]*D[:,v])))
    return raw,D,D.astype(float),miss,np.flatnonzero((sizes<=1)|(sizes>=10))

def optimum(raw,D,B,miss,cols,t):
    n=len(miss)
    # First row per corridor: even length 2s; second row: odd length 2s+1.
    s0=np.array([1 if t>>i&1 else 2 for i in miss],dtype=np.int8)
    s1=3-s0
    rhs=np.r_[-np.ones(n,dtype=int),np.zeros(n,dtype=int)]
    h=np.array([2]+[1]*26)
    for _ in range(180):
        d=D[cols]; k=len(cols)
        H=np.empty((27,k+1),np.int8); H[0,:]=1;H[0,-1]=-1
        H[1:,:k]=d[:,:26].T; H[1:,-1]=0
        J=np.empty((2*n,k+1),np.int8)
        J[:n,:k]=-d[:,26:].T; J[n:,:k]=d[:,26:].T
        J[:n,-1]=-s0; J[n:,-1]=-s1
        r=linprog(np.r_[np.zeros(k),1],A_eq=H,b_eq=h,A_ub=J,b_ub=rhs,
                  method="highs-ds")
        assert r.success,r.message
        y=r.eqlin.marginals; z=r.ineqlin.marginals
        score=B@np.r_[y[1:],z[n:]-z[:n]]+y[0]
        if score.max()<3e-8: break
        score[cols]=-np.inf
        good=np.flatnonzero(score>1e-8)
        if len(good)>50: good=good[np.argpartition(score[good],-50)[-50:]]
        assert len(good)
        cols=np.union1d(cols,good)
    else: raise RuntimeError("pricing did not converge")
    supp=np.flatnonzero(r.x>1e-10)
    rat=lambda x:Q(float(x)).limit_denominator(10**6)
    sol=[rat(r.x[i]) for i in supp]
    def check(sol):
        den=lcm(*(x.denominator for x in sol))
        a=np.array([int(x*den) for x in sol],dtype=object)
        return (min(a)>=0 and all(H[:,supp]@a==h.astype(object)*den)
                and all(J[:,supp]@a<=rhs.astype(object)*den))
    if not check(sol):
        from scipy.linalg import qr
        import sympy as sp
        tight=np.abs(r.ineqlin.residual)<1e-8
        M=np.vstack((H[:,supp],J[tight][:,supp]))
        piv=qr(M.T.astype(float),pivoting=True,mode="economic")[2][:len(supp)]
        zz=sp.Matrix(M[piv].tolist()).inv(method="DM")*sp.Matrix(np.r_[h,rhs[tight]][piv].tolist())
        sol=[Q(int(x.p),int(x.q)) for x in zz]
        assert check(sol)
    assert supp[-1]==k
    ratio=2+sol[-1]
    w=[rat(x) for x in y[1:]]; p=[rat(-x) for x in z]
    for j,i in enumerate(miss):
        a,b=E[i]; w[a]+=p[j]; w[b]+=p[j]
    den=lcm(*(x.denominator for x in w+p))
    W=[int(den*x) for x in w+p]; div=reduce(gcd,W)
    W=[x//div for x in W]; assert min(W)>=0
    w,p=W[:26],W[26:]
    a=w[:]; b=[]; K=0; total=sum(a); nonzero=[]
    for j,i in enumerate(miss):
        u,v=E[i]; p0,p1=p[j],p[n+j]; x,y=int(s0[j]),int(s1[j])
        a[u]-=p0; a[v]-=p0; b.append(p0-p1)
        K+=x*p0+y*p1
        total+=(2*x-1)*p0+2*y*p1
        if p0: nonzero.append((i,2*x,p0))
        if p1: nonzero.append((i,2*y+1,p1))
    v=D@np.array(a+b,dtype=np.int64 if K+sum(map(abs,a+b))<2**62 else object)+K
    alpha=int(v.max())
    assert Q(total,alpha)==ratio
    active=cols[supp[:-1]]
    witness=(w,nonzero,total,alpha,f"{int(raw[np.argmax(v)]):07x}",len(raw),
             [(f"{int(raw[i]):07x}",str(x)) for i,x in zip(active,sol[:-1])])
    return ratio,witness,active

# Examine all alpha-11 deletions of each root, not just the maximal selection.
roots="""18bc56f8165ac6d993 1929c9f44d0d979cad 18d689f44599aca79e
1945263b0ef2899a79 0654252a4b52eabb9d 3d2534b11f22d599d9
1f2528b294f6cd9e66 146ca9f34eb6dac6b5 146a39e25e9aca56b6
1e1d9ab195eac5b67a 0643b8059cddeaa5ca 1ad619f44591aca79e""".split()
families=[]
for text in roots:
    root=int(text,16)
    U=descendants(root)
    U.sort(); rng.shuffle(U)
    families.append(U)
    print("root",text,"alpha11_submasks",len(U),
          "eligible_full_pairings",sum(sum(1 for _ in choices(m)) for m in U),flush=True)

best=Q(0); hist=Counter(); seen=set(); partial=Counter(); completed=Counter()
last=time.monotonic()
for j,(text,family) in enumerate(zip(roots,families)):
    # Reserve time for structurally different roots if an early family is large.
    until=min(start+263,time.monotonic()+max(13,(start+255-time.monotonic())/(len(roots)-j)))
    new=0; checked=0; done=True
    for m in family:
        TT=list(choices(m)); rng.shuffle(TT)
        fresh=[t for t in TT if (m,t) not in seen]
        if fresh: raw,D,B,miss,init=data(m)
        for t in fresh:
            if time.monotonic()>until: done=False; break
            ratio,cert,active=optimum(raw,D,B,miss,init,t)
            init=np.union1d(init,active)
            seen.add((m,t)); hist[ratio]+=1; new+=1
            if ratio>best:
                best=ratio
                print("record",str(best),"U",f"{m:018x}","L",f"{t:018x}",
                      "terminal_weights",cert[0],"internal_(edge,length,weight)",cert[1],
                      "W,alpha,argmax,subset_count",cert[2:6],
                      "exact_primal_(terminal_mask,mass)",cert[6],flush=True)
        if not done: break
        checked+=1
    print("root_done",text,"all",done,"complete_submasks",checked,"new_exact_optima",new,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()>start+263: break
print("distinct_exact_optima",len(seen),"histogram",{str(k):v for k,v in sorted(hist.items())},
      flush=True)
```
