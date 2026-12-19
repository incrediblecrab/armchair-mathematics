```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Glue the exact 11- and 12-vertex rooted pair catalogues by edge counts
# BEFORE choosing their common order. Each variable counts blue edges in
# one anchor-support cell. Only discard a budget with an integer-checked
# separating inequality, never on a numerical solver status.
start = monotonic()
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def choose2(n): return n*(n-1)//2
def cap(n): return choose2(n) if n<=4 else 4*n-10

sub=[1]*4096
for m in range(1,4096):
    b=m&-m
    sub[m]=sub[m^b] | (sub[m^b]<<b)
ok=[]
for n in range(12):
    M=(1<<n)-1
    row=[(1<<(M+1))-1]
    for j in range(n):
        good=sum(1<<r for r in range(M+1) if not ((M^r)&((M^r)-1)&(1<<j)))
        row += [x&good for x in row]
    ok.append(row)
cat={11:[],12:[]}
emin=[100]*13
emax=[-1]*13
def grow(n,ind,right,four,g):
    e=choose2(n)-g.bit_count()
    if e<emin[n]: emin[n]=e
    if e>emax[n]: emax[n]=e
    if n>=11:
        cat[n].append(g)
        if n==12: return
    M=(1<<n)-1
    opts=ind & ok[n][four]
    while opts:
        q=opts&-opts
        opts^=q
        r=q.bit_length()-1
        b=M^r
        h=right&b
        grow(n+1,ind|((ind&sub[b])<<(1<<n)),right|b,
             four|(b&((1<<max(0,h.bit_length()-1))-1)),g|(r<<choose2(n)))
grow(0,1,0,0,0)
assert [len(cat[n]) for n in (11,12)]==[288512,301]
print("triangle-free ordered edge minima/maxima by size:",emin,emax,flush=True)

# For fixed ordered red marks i,j, A=N_R(j), B=N_R(i), D=the rest.
# Record (blue AB, AD, BD, DD); A and B are blue cliques.
spectra=defaultdict(set)
pc=np.array([i.bit_count() for i in range(4096)],dtype=np.int16)
for n in (11,12):
    for off in range(0,len(cat[n]),16000):
        chunk=cat[n][off:off+16000]
        R=np.zeros((len(chunk),n),dtype=np.int16)
        for j in range(1,n):
            R[:,j]=np.array([(g>>choose2(j))&((1<<j)-1) for g in chunk],dtype=np.int16)
        for i,j in combinations(range(n),2):
            R[:,i] |= ((R[:,j]>>i)&1)<<j
        deg=n-1-pc[R]
        ed=deg.sum(axis=1)//2
        for i,j in combinations(range(n),2):
            ids=np.flatnonzero((R[:,i]>>j)&1)
            if not len(ids): continue
            A,B=R[ids,j],R[ids,i]
            a,b=pc[A],pc[B]
            D=((1<<n)-1)^A^B
            d=n-a-b
            assert np.all(pc[D]==d)
            sa=np.zeros(len(ids),dtype=np.int16); sb=sa.copy(); rd=sa.copy()
            for v in range(n):
                sa+=((A>>v)&1)*deg[ids,v]
                sb+=((B>>v)&1)*deg[ids,v]
                rd+=((D>>v)&1)*pc[R[ids,v]&D]
            dd=d*(d-1)//2-rd//2
            sa-=a*(a-1); sb-=b*(b-1)
            en=ed[ids]-(a*(a-1)+b*(b-1))//2
            ab=sa+sb-en+dd
            ad=sa-ab; bd=sb-ab
            assert np.all(ab>=0) and np.all(ad>=0) and np.all(bd>=0)
            code=a.astype(np.int64)
            for x in (b,d,ab,ad,bd,dd): code=32*code+x
            for z in np.unique(code).tolist():
                ds=[]
                for _ in range(7): ds.append(z%32); z//=32
                a0,b0,d0,h,l,r,t=reversed(ds)
                spectra[a0,b0,d0].add((h,l,r,t))
                spectra[b0,a0,d0].add((h,r,l,t))
print("rooted size triples, number of edge-count vectors:",
      {k:len(v) for k,v in sorted(spectra.items())},flush=True)

# Store small integral support-function inequalities for each spectrum.
@lru_cache(None)
def facets(key):
    P=np.array(sorted(spectra[key]),dtype=int)
    normals=[]
    # Remove constant coordinates before choosing directions.
    const=[k for k in range(4) if np.all(P[:,k]==P[0,k])]
    for k in const:
        u=np.zeros(4,dtype=int); u[k]=1
        normals.extend([(u,P[0,k]),(-u,-P[0,k])])
    free=[k for k in range(4) if k not in const]
    for co in product((-1,0,1),repeat=len(free)):
        if not any(co): continue
        u=np.zeros(4,dtype=int); u[free]=co
        normals.append((u,int(np.max(P@u))))
    return normals

single=(1,2,4,8)
others=tuple(i for i in range(1,16) if i.bit_count()>=2)
perms=[]
for p in permutations(range(4)):
    perms.append(tuple(sum(1<<p[v] for v in bits(m)) for m in range(16)))
@lru_cache(None)
def canon(t):
    return min(tuple(t[p[m]-1] for m in range(1,16)) for p in perms)
profiles={s:set() for s in (26,27,28)}
for ns in product(range(2,5),repeat=4):
    left=21-sum(ns)
    if left not in (5,6,7): continue
    for ds in combinations_with_replacement(others,left):
        s=sum(ns)+sum(m.bit_count() for m in ds)
        if s not in profiles: continue
        t=[0]*15
        for m,n in zip(single,ns): t[m-1]=n
        for m in ds: t[m-1]+=1
        if min(sum(t[m-1] for m in range(1,16) if m&(1<<i)) for i in range(4))<6: continue
        profiles[s].add(canon(tuple(t)))
print("support orbits before local filters:",{s:len(a) for s,a in profiles.items()},
      "seconds",round(monotonic()-start,1),flush=True)

def setup(t):
    ms=tuple(m for m in range(1,16) if t[m-1])
    N=[1]*4+[t[m-1] for m in ms]
    n=len(N); groups=tuple(range(n))
    ix={m:4+k for k,m in enumerate(ms)}
    C=[{a,ix[1<<a]} for a in range(4)]
    d=[sum(t[m-1] for m in ms if m>>i&1) for i in range(4)]
    H=[set(groups)-{i}-{ix[m] for m in ms if m>>i&1} for i in range(4)]
    def size(I): return sum(N[i] for i in I)
    P={(a,b):H[c]&H[f] for a,b in combinations(range(4),2)
       for c,f in [sorted(set(range(4))-{a,b})]}
    for (a,b),I in P.items():
        key=(size(C[a]),size(C[b]),t[(1<<a|1<<b)-1])
        if size(I)>12 or (size(I)>=11 and not spectra[key]): return 'pair catalogue'
    if any(size(P[a,b])==size(P[c,f])==12 for a,b,c,f in
           ((0,1,2,3),(0,2,1,3),(0,3,1,2))): return 'disjoint T at minimum'
    cell=[(i,j) for i in groups for j in range(i,n) if i!=j or N[i]>=2]
    nv=len(cell); eye=np.eye(nv,dtype=np.int64)
    M={ij:eye[k] for k,ij in enumerate(cell)}
    z=np.zeros(nv,dtype=np.int64)
    def edge(i,j): return M.get((min(i,j),max(i,j)),z)
    def inside(I): return sum((M[i,j] for i,j in cell if i in I and j in I),z)
    def cross(I,J): return sum((edge(i,j) for i in I for j in J),z)
    def incident(i,I):
        return sum((edge(i,j)*(1+int(i==j)) for j in I),z)
    total=inside(groups)
    lo=[]; hi=[]
    for i,j in cell:
        u=choose2(N[i]) if i==j else N[i]*N[j]
        fixed=None
        if j<4: fixed=0
        elif i<4: fixed=(ms[j-4]>>i)&1
        elif i==j and ms[i-4].bit_count()==1: fixed=1
        lo.append(u if fixed==1 else 0); hi.append(0 if fixed==0 else u)
    def add(row,b):
        lhs.append(row); rhs.append(b)
    lhs=[]; rhs=[]
    add(-total,-89)
    for k in range(3):
        for Q in combinations(range(4),k):
            I=set(groups)
            for q in Q: I &= H[q]
            ni=size(I)
            for g in I:
                req=ni-1-(18,12,5)[k]
                if not k and g>=4 and ms[g-4].bit_count()==1:
                    req=max(req,d[ms[g-4].bit_length()-1])
                if req>0: add(-incident(g,I),-N[g]*req)
            if k==1 and ni==18:
                add(-inside(I),-58); add(inside(I)-total,-29)
            if k==2: add(-inside(I),-emin[ni])
    # AP-free edge cap on the four cliques and their unions with all
    # subfamilies of nonsingleton support classes. Also impose it on
    # the red neighbourhoods and each pair block plus ONE outside vertex.
    units=C+[{ix[m]} for m in ms if m.bit_count()>1]
    for h in range(1,1<<len(units)):
        I=set().union(*(units[j] for j in bits(h)))
        if size(I)>=6: add(inside(I),cap(size(I)))
    for I in list(P.values())+H:
        q=size(I); v=inside(I)
        add(v,cap(q))
        for g in set(groups)-I:
            add(N[g]*v+incident(g,I),N[g]*cap(q+1))
    for (a,b),I in P.items():
        U=C[a]; W=C[b]; D=I-U-W
        key=size(U),size(W),size(D)
        if size(I)>=11:
            X=np.array([cross(U,W),cross(U,D),cross(W,D),inside(D)])
            for u,bd in facets(key): add(u@X,bd)
    A=np.vstack(lhs); b=np.array(rhs,dtype=np.int64)
    lo=np.array(lo,dtype=np.int64); hi=np.array(hi,dtype=np.int64)
    # Substitute fixed cells, then discard inequalities automatically
    # satisfied throughout the variable box.
    b=b-A@lo
    free=hi>lo; A=A[:,free]; ub=(hi-lo)[free]
    keep=(np.maximum(A,0)@ub>b)
    A=A[keep]; b=b[keep]
    return A,b,ub,int(sum(lo)),tuple(sorted(size(I) for I in P.values()))

def cert(obj,eb):
    A,b,ub,fixed,_=obj
    A=np.vstack((A,np.ones(len(ub),dtype=np.int64)))
    b=np.append(b,eb-fixed)
    # Minimize a common violation. The returned dual is ONLY a hint.
    M=np.column_stack((A,-np.ones(len(A))))
    res=linprog([0]*len(ub)+[1],A_ub=M,b_ub=b,bounds=[(0,int(h)) for h in ub]+[(0,None)],
                method='highs')
    if not res.success: return 'solver-unknown'
    if res.fun<1e-8: return 'LP passes'
    for den in (1000,1000000,1000000000):
        w=np.rint(np.maximum(0,-res.ineqlin.marginals)*den).astype(np.int64)
        # min wAx over the integer box strictly exceeds wb.
        u=w@A
        gap=int(np.minimum(u,0)@ub-w@b)
        if gap>0: return 'integer dual excludes'
    return 'unverified'

stats=Counter(); dist=Counter(); live=defaultdict(list)
for s in profiles:
    for t in sorted(profiles[s]):
        if monotonic()-start>280: break
        obj=setup(t)
        if isinstance(obj,str):
            stats[s,obj]+=1
            continue
        for eb in ((90,) if s==26 else (89,90)):
            st=cert(obj,eb)
            stats[s,eb,st]+=1
            if st=='LP passes':
                live[s,eb].append(t)
                dist[s,eb,max(obj[-1]),obj[-1].count(12)]+=1
    print("s",s,"results",{k:v for k,v in stats.items() if k[0]==s},
          "seconds",round(monotonic()-start,1),flush=True)
print("remaining profile counts by (s,budget,largest pair block,#size12):",dict(sorted(dist.items())))
for k,L in live.items():
    print("sample",k,[(m,n) for m,n in enumerate(L[0],1) if n])
```
