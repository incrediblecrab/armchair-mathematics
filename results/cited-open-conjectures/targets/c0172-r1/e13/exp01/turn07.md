```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import numpy as np
from pysat.solvers import Solver

def sector(wide,leaf,fill):
    path=[0,3,4,1]
    core=5+int(leaf is not None)
    arcs=[]; s=core
    for j in range(3):
        length=1+int(j==wide)
        arcs.append([core+(i-core)%4 for i in range(s,s+length+1)])
        s+=length
    Z,X,Y=(arc[0] for arc in arcs)
    F=[(0,2,X),(2,1,Y)]+[(u,v,Z) for u,v in zip(path,path[1:])]
    for j,(v,arc) in enumerate(zip((0,2,1),arcs)):
        if j==leaf:
            F.extend([(v,5,arc[0]),(v,5,arc[-1])]); v=5
        F.extend((v,x,y) for x,y in zip(arc,arc[1:]))
    q=list(range(core,core+4))
    if fill<2:
        q=q[fill:]+q[:fill]
        H=[(q[0],q[1],q[2]),(q[0],q[2],q[3])]
        M=H
    else:
        H=[(core+4,x,q[(i+1)%4]) for i,x in enumerate(q)]
        mask=(5,10,7,11,13,14,15)[fill-2]
        M=[f for i,f in enumerate(H) if mask>>i&1]
    return F+H,M,core,path

def adj(F):
    A=[set() for _ in range(max(map(max,F))+1)]
    for f in F:
        for i,v in enumerate(f): A[v].update((f[i-1],f[(i+1)%3]))
    return A

def actual(F,M):
    n=len(adj(F))
    H=[f for f in F if f not in M]
    for i,f in enumerate(M):
        H.extend((n+i,x,y) for x,y in combinations(f,2))
    return adj(H)

def join(i,j):
    F,M,_,p=sector(*i); H,N,_,q=sector(*j)
    shift=len(adj(F))-3
    def move(v): return v if v<3 else v+shift
    def tri(f): return tuple(map(move,f))
    return F+list(map(tri,H)),M+list(map(tri,N)),p+list(map(move,q[-2:0:-1]))

def edges(t): return [tuple(sorted(e)) for e in combinations(t,2)]

def flip(F,M,r):
    A=adj(F); n=len(A)
    S=F+[(n,x,r[i-1]) for i,x in enumerate(r)]
    opp=defaultdict(list)
    for t in S:
        for i,x in enumerate(t):
            opp[tuple(sorted((t[i-1],t[(i+1)%3])))].append(x)
    assert n+1-len(opp)+len(S)==2 and all(len(z)==2 and z[0]!=z[1] for z in opp.values())
    ix={e:i+1 for i,e in enumerate(opp)}
    cnf=[]; incoming=defaultdict(list)
    for e,z in opp.items(): incoming[tuple(sorted(z))].append(ix[e])
    for f in S: cnf.extend([-ix[e],-ix[g]] for e,g in combinations(edges(f),2))
    k=len(ix); keep={}
    for e in set(ix)|set(incoming):
        k+=1; keep[e]=k
        lits=([-ix[e]] if e in ix else [])+incoming[e]
        cnf.append([-k]+lits)
        cnf.extend([k,-p] for p in lits)
    touch=set().union(*M)
    for t in M: cnf.extend([keep[e]] for e in edges(t))
    for v,N in enumerate(A):
        if v in touch: continue
        choices=[]
        for Q in combinations(N,min(3,len(N))):
            es=edges(Q)
            if all(e in keep for e in es):
                k+=1; choices.append(k)
                cnf.extend([-k,keep[e]] for e in es)
        cnf.append(choices)
    with Solver(name='g3',bootstrap_with=cnf) as s:
        if not s.solve(): return False
        pos=set(s.get_model())
    sel={e for e,h in ix.items() if h in pos}
    new=(set(ix)-sel)|{tuple(sorted(opp[e])) for e in sel}
    assert all(len(sel&set(edges(t)))<=1 for t in S)
    assert all(set(edges(t))<=new for t in M)
    assert all(v in touch or any(set(edges(Q))<=new for Q in combinations(N,min(3,len(N))))
               for v,N in enumerate(A))
    return True

pc=np.array([i.bit_count() for i in range(16)],np.uint8)
sat=np.where(pc>=3,15,np.arange(16))
rows=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def index(row): return 16*row[0]+4*row[1]+row[2]
relabels=[]
for p in permutations(range(4)):
    inv=[p.index(c) for c in range(4)]
    invmask=[sum(1<<inv[c] for c in range(4) if m>>c&1) for m in range(16)]
    relabels.append(([index([inv[c] for c in row]) for row in rows],invmask))

Qs=[15]+[q for q in range(16) if pc[q]==2]+[1,2,4,8]
sign=np.array([1]+[-1]*6+[2]*4)
weights=(np.array([4,12,12,12,24])[:,None,None,None]*
         sign[None,:,None,None]*sign[None,None,:,None]*sign[None,None,None,:]).ravel()
for a,b in product(range(1,16),repeat=2):
    assert sum(s for q,s in zip(Qs,sign) if not ((a|b)&~q))==((a|b).bit_count()>=3)

def kernel(key):
    F,M,n,path=sector(*key); A=actual(F,M)
    term=range(n,n+4)
    fixed=dict(zip(M[0],range(3)))
    other=sorted(set(range(n,len(A)))-fixed.keys())
    grouped=defaultdict(Counter)
    for row in product(range(4),repeat=len(other)):
        c={**fixed,**dict(zip(other,row))}
        def mask(N): return sum(1<<k for k in {c[v] for v in N if v>=n})
        if any(mask(A[v]).bit_count()<min(3,len(A[v])) for v in range(n+4,len(A))):
            continue
        grouped[tuple(c[x] for x in term)][tuple(int(sat[mask(A[x])]) for x in term)]+=1
    C=np.indices((4,)*n,dtype=np.uint8).reshape(n,-1)
    def coremask(N):
        z=np.zeros(C.shape[1],dtype=np.uint8)
        for v in N:
            if v<n: z|=np.uint8(1)<<C[v]
        return z
    masks=[coremask(N) for N in A[:n+4]]
    D=np.zeros(64*4096,dtype=np.int64)
    for word,grp in grouped.items():
        seen=[masks[v]|sum(1<<k for k in {word[x-n] for x in A[v] if x>=n}) for v in range(n)]
        ok=np.logical_and.reduce([pc[seen[v]]>=min(3,len(A[v])) for v in range(3,n)])
        counts=np.zeros(C.shape[1],dtype=np.int64)
        for sets,h in grp.items():
            valid=ok.copy()
            for v,m in zip(term,sets):
                if m!=15: valid&=pc[masks[v]|m]>=min(len(A[v]),3)
            counts+=valid*h
        idx=C[0].astype(np.int64)*16+C[1]*4+C[2]
        for m in seen[:3]: idx=16*idx+sat[m]
        np.add.at(D,idx,counts)
    D=D.reshape(64,16,16,16)
    S=np.zeros((5,16,16,16),dtype=np.int64)
    for old,inv in relabels: S+=D[np.ix_(old,inv,inv,inv)]
    for ax in (1,2,3):
        V=np.moveaxis(S,ax,0)
        for bit in (1,2,4,8):
            for m in range(16):
                if m&bit: V[m]+=V[m^bit]
    return S[np.ix_(range(5),Qs,Qs,Qs)].ravel()

# Independent check on the whole graph. Choose conditioning vertices
# before allocating any factor; enumerate their colors rather than
# failing, approximating the count, or allocating an oversized table.
def whole(F,M):
    A=actual(F,M); assert len(A)<32
    def plan(pins):
        scopes=[N-pins for N in A]
        free=set(range(len(A)))-pins
        order=[]; width=0
        while free:
            k,v,S=min((len(S),v,S) for v in free
                      for S in [set().union(*(s for s in scopes if v in s))])
            width=max(width,k); order.append(v); free.remove(v)
            scopes=[s for s in scopes if v not in s]+[S-{v}]
        return width,order
    (width,order),t=min((plan(set(t)),t) for t in M)
    fixed=dict(zip(t,(0,1,2))); extra=[]
    while width>9:
        (width,order),v=min((plan(set(fixed)|set(extra)|{v}),v) for v in order)
        extra.append(v)
    total=0
    for row in product(range(4),repeat=len(extra)):
        fx={**fixed,**dict(zip(extra,row))}
        fs=[]; const=1
        for N in A:
            m=sum(1<<k for k in {fx[v] for v in N&fx.keys()})
            if m.bit_count()>=min(3,len(N)): continue
            s=tuple(sorted(N-fx.keys())); z=np.uint8(m)
            for j in range(len(s)):
                z=z|np.array([1,2,4,8],np.uint8).reshape((1,)*j+(4,)+(1,)*(len(s)-j-1))
            fs.append((s,(pc[z]>=min(3,len(N))).astype(np.uint64)))
        for v in order:
            B=[(s,a) for s,a in fs if v in s]
            if not B: const*=4; continue
            S=tuple(sorted(set().union(*(s for s,a in B))))
            assert len(S)<=9
            z=np.uint64(1)
            for s,a in B: z=z*a.reshape(tuple(4 if x in s else 1 for x in S))
            fs=[(s,a) for s,a in fs if v not in s]
            fs.append((tuple(x for x in S if x!=v),z.sum(axis=S.index(v),dtype=np.uint64)))
        for s,a in fs:
            assert not s
            const*=int(a)
        total+=const
    return 24*total

def sat_zero(F,M):
    A=actual(F,M); cnf=[]
    for v,N in enumerate(A):
        cs=[4*v+j+1 for j in range(4)]
        cnf.append(cs); cnf.extend([-a,-b] for a,b in combinations(cs,2))
        d=min(3,len(N))
        for q in combinations(range(4),d-1):
            cnf.append([4*x+j+1 for x in N for j in range(4) if j not in q])
    with Solver(name='m22',bootstrap_with=cnf) as s: return not s.solve()

keys=list(product(range(3),(None,0,1,2),range(9)))
T={k:kernel(k) for k in keys}
B={k:v*weights for k,v in T.items()}
bound=max(int(v.max()) for v in T.values())*max(int(np.abs(v).sum()) for v in B.values())
assert bound<2**63
for i,j in [(keys[0],keys[0]),((1,None,2),(2,0,5)),((0,1,8),(2,2,7))]:
    F,M,r=join(i,j)
    a=int(T[i]@B[j]); b=whole(F,M)
    print("Independent centered counts",i,j,a,b,flush=True)
    assert a==b
st=Counter(); lo=hi=None; ns=set()
for h,i in enumerate(keys):
    for j in keys[h:]:
        F,M,r=join(i,j)
        f=flip(F,M,r); c=int(T[i]@B[j])
        st[f,int(i[2]>=2)+int(j[2]>=2)]+=1
        ns.add(len(actual(F,M)))
        if not c:
            assert sat_zero(F,M)
            print("INDEPENDENT ZERO",i,j,F,[F.index(t) for t in M],r,flush=True)
            raise SystemExit
        assert c>0
        if not f:
            if lo is None or c<lo[0]: lo=c,i,j
            if hi is None or c>hi[0]: hi=c,i,j
    if (h+1)%36==0: print("Completed sectors",h+1,"running counts",dict(st),flush=True)
print("Quadrilateral-port pairs",sum(st.values()),"flip status and number of wheel fillings",dict(st))
print("Actual graph orders",sorted(ns),"uncertified labeled count extremes",lo,hi)
if lo:
    F,M,r=join(lo[1],lo[2])
    print("Minimum face list, mask, rim",F,[F.index(t) for t in M],r)
```
