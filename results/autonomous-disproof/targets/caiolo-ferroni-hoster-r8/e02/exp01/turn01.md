```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="dual_chow_3sum_", dir=".")).resolve()
src = r'''
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

x = sp.Symbol("x")

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def extend(U,v):
    if U >> v & 1:
        return U
    return U | sum(1 << (u^v) for u in bits(U))

def span(m):
    U=1
    for v in bits(m):
        U=extend(U,v)
    return U

def dim(U):
    return U.bit_count().bit_length()-1

@cache
def spaces(n):
    rows={1}
    for v in range(1,1<<n):
        rows |= {extend(U,v) for U in rows}
    return sorted(rows)

@cache
def gauss(n,k):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1)+(1<<k)*gauss(n-1,k)

@cache
def left(a,deleted):
    # Fix the small coordinate subspace C containing T and the deletions
    # pointwise. An orbit is (U intersect C, dim(projection of U mod C)).
    p=max([0]+[v.bit_length()-2 for v in deleted])
    assert p<=a
    c=p+2
    states=[(K,j) for K in spaces(c) for j in range(a-p+1)]
    dead=15 | sum(1<<v for v in deleted)
    data=[]
    ii=[]; jj=[]; vv=[]
    for i,(K,j) in enumerate(states):
        A=K if j else span(K & ~dead)
        data.append((K&15,dim(K)+j,A&15,dim(A)+j))
        for h,(L,k) in enumerate(states):
            if K & ~L or k<j: continue
            # Extend the projected subspace, then extend its graph modulo L.
            count=gauss(a-p-j,k-j) << ((k-j)*(c-dim(L)))
            ii.append(i); jj.append(h); vv.append(count)
    N=len(states)
    Z=csr_matrix((np.array(vv,dtype=np.int64),(ii,jj)),shape=(N,N))
    return Z,data,states.index((1,0))

@cache
def parts(n):
    if not n: return [()]
    bit=1<<(n-1)
    out=[]
    for P in parts(n-1):
        out.append(P+(bit,))
        for i,s in enumerate(P):
            out.append(P[:i]+(s|bit,)+P[i+1:])
    return out

@cache
def right_zeta(b,q):
    # Fix the three boundary vertices and all q external deletion endpoints.
    n=b+3; fixed=(1<<(3+q))-1
    ids={}; reps=[]; lookup={}
    for P in parts(n):
        typ=tuple(sorted(((m&fixed)<<4)+(m&~fixed).bit_count() for m in P))
        if typ not in ids:
            ids[typ]=len(reps); reps.append(P)
        lookup[P]=ids[typ]
    ii=[]; jj=[]; vv=[]
    for i,P in enumerate(reps):
        un=[0]*(1<<len(P))
        for m in range(1,len(un)):
            u=m&-m
            un[m]=un[m^u]|P[u.bit_length()-1]
        cnt=Counter(lookup[tuple(un[m] for m in g)] for g in parts(len(P)))
        ii.extend([i]*len(cnt)); jj.extend(cnt); vv.extend(cnt.values())
    N=len(reps)
    Z=csr_matrix((np.array(vv,dtype=np.int64),(ii,jj)),shape=(N,N))
    return Z,reps,lookup[tuple(1<<i for i in range(n))]

def trace(P):
    t=1
    for m in P:
        if m&3==3: t|=2
        if m&5==5: t|=4
        if m&6==6: t|=8
    return t

@cache
def right(b,edges):
    endpoints=sorted({v for e in edges for v in e if v>=3})
    rename={v:3+i for i,v in enumerate(endpoints)}
    dead={tuple(sorted(rename.get(v,v) for v in e)) for e in edges}
    dead.update([(0,1),(0,2),(1,2)])
    n=b+3
    Z,reps,bot=right_zeta(b,len(endpoints))
    adj=[sum(1<<v for v in range(n) if v!=u and tuple(sorted((u,v))) not in dead)
         for u in range(n)]
    comps=[()]*(1<<n)
    for m in range(1,1<<n):
        seen=m&-m; todo=seen
        while todo:
            u=todo&-todo
            todo ^= u
            new=adj[u.bit_length()-1]&m&~seen
            todo |= new; seen |= new
        comps[m]=(seen,)+comps[m^seen]
    data=[]
    for P in reps:
        Q=tuple(t for s in P for t in comps[s])
        data.append((trace(P),n-len(P),trace(Q),n-len(Q)))
    return Z,data,bot

def exact_dot(Z,M):
    bound=int(Z.sum(axis=1).max())*int(M.max())
    if bound >= 2**63:
        raise ArithmeticError(("sparse integer product bound",bound))
    return Z@M

def compute(a,b,deleted=(),edges=()):
    L,ld,lb=left(a,tuple(sorted(deleted)))
    R,rd,rb=right(b,tuple(sorted(edges)))
    nl,nr=len(ld),len(rd)
    rt,rr,st,sr=np.array(rd).T
    tdim=np.array([dim(i) for i in range(16)])
    ranks=np.full((nl,nr),-1,dtype=np.int8)
    for i,(lt,lr,ut,ur) in enumerate(ld):
        full=lr+rr-dim(lt)
        # Intersect the base flat with the survivors and recompute its binary
        # rank. Keep its unique minimal lift: exactly the rank-preserving one.
        live=ur+sr-tdim[ut&st]
        ok=(rt==lt)&(live==full)
        ranks[i,ok]=full[ok]
    r=int(ranks.max())
    groups=[np.where(ranks==s) for s in range(r+1)]
    assert len(groups[0][0])==len(groups[r][0])==1
    weights=L.getrow(lb).toarray().ravel()[:,None]*R.getrow(rb).toarray().ravel()
    f=tuple(int(weights[g].sum()) for g in groups)
    h=np.zeros((nl,nr,r+1),dtype=np.int64)
    for s,g in enumerate(groups):
        h[g[0],g[1],r-s]=(-1)**(r-s)
    for t in range(r,-1,-1):
        g=groups[t]
        val=h[g]
        w=max(1,r-t)
        assert not val[:,w:].any() and np.array_equal(val[:,:w],val[:,w-1::-1])
        assert val.min()>=0
        if t==0: break
        v=np.zeros((nl,nr,w),dtype=np.int64)
        v[g]=val[:,:w]
        v=exact_dot(R,v.transpose(1,0,2).reshape(nr,-1)).reshape(nr,nl,w).transpose(1,0,2)
        v=exact_dot(L,v.reshape(nl,-1)).reshape(nl,nr,w)
        for s in range(t):
            d=t-s; low=groups[s]; add=v[low]; cur=h[low]
            assert int(np.abs(cur).max())+(d+1)*int(add.max()) < 2**63
            if d%2==0: add=-add
            for shift in range(d+1):
                cur[:,shift:shift+w]+=add
            h[low]=cur
    return tuple(map(int,h[lb,rb,:r])),f

def cases(a,b):
    ed=[e for e in combinations(range(b+3),2) if e[1]>=3]
    yield (),()
    yield (4,),()
    yield (4,5),()
    if a>=2: yield (4,8),()
    for k in (1,2):
        seen=set()
        for es in combinations(ed,k):
            shape=tuple(sorted(sum(v<3 for v in e) for e in es))
            common=set.intersection(*(set(e) for e in es)) if k==2 else set()
            key=shape,tuple(v<3 for v in common)
            if key in seen: continue
            seen.add(key)
            yield (),es
            if k==1: yield (4,),es

def check(h):
    P=sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
    while P.eval(0)==0: P=P.exquo(sp.Poly(x,x))
    S=P.sqf_part()
    roots=int(S.count_roots(-sp.oo,0))
    return roots,S.degree()

def gamma(h):
    d=len(h)-1; g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

def run(a,b):
    rows=[]
    for dl,dr in cases(a,b):
        h,f=compute(a,b,dl,dr)
        count,deg=check(h)
        if count!=deg:
            print("CANDIDATE",a,b,dl,dr,h,f,count,deg,flush=True)
            return
        roots=np.sort(np.log(-np.roots(h[::-1]).real))
        gap=float(np.min(np.diff(roots)))
        rows.append((gap,dl,dr,gamma(h),count,deg))
        if not(dl or dr):
            print("BASE",a,b,"flat counts",f,"H ascending",h,flush=True)
    print("SWEEP",a,b,"representatives",len(rows),"distinct gamma",
          len({z[3] for z in rows}),"Sturm (negative,sqf degree)",
          dict(Counter(z[4:] for z in rows)),"tightest log gap, deletions, gamma, counts",
          min(rows),flush=True)
'''
(work/"experiment.py").write_text(src)
print("MODULE",work/"experiment.py",flush=True)
exec(compile(src,str(work/"experiment.py"),"exec"))
for a,b in [(2,3),(3,3),(2,4),(4,3),(3,4),(2,5)]:
    run(a,b)
```
