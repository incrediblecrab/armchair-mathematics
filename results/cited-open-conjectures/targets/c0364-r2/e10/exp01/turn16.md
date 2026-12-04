```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd,lcm
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
idx={p:k for k,p in enumerate(P)}
inner=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[idx.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inner]
ALL=(1<<84)-1
ei={frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
walls=[[sum(1<<l for l,e in enumerate(edges) if idx[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(t for j,t in enumerate(ws) if not m>>j&1) for m in range(128)] for ws in walls]
def lit(i,h): return 1+int(i)+(h-1)*84
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
stars=[]
for k in inner:
    i,j=P[k]
    sp=[ei[frozenset((k,idx[i+x,j+y]))] for x,y in dirs]
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        for a,b,c,d in (z,(z[2],z[3],z[0],z[1])):
            for x,y in product(range(3),repeat=2):
                lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
                for t in range(max(1,x+y-1),min(2,x+y)+1):
                    base.append(lo+[lit(c,t),lit(d,x+y+1-t)])
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        orig=u
        for st,cs in stars:
            v=u&st
            if v!=st and v:
                t=0
                for c in cs:
                    if c&v==c: t|=c
                u&=~(v^t)
        if orig==u: return u
@lru_cache(maxsize=256)
def kernel(u):
    eq=D[list(bits(ALL^u))].copy()
    B=np.eye(21,dtype=np.int64)
    while eq.size and np.any(eq):
        rr,cc=np.where(abs(eq)==1)
        if not len(rr):
            import sympy as sy
            ns=sy.Matrix(eq.tolist()).nullspace()
            C=np.array([[int(v[i]*lcm(*(int(x.q) for x in v))) for i in range(len(v))] for v in ns],dtype=np.int64)
            B=B@C.T
            break
        i,j=int(rr[0]),int(cc[0])
        r=eq[i]*eq[i,j]
        keep=np.arange(eq.shape[1])!=j
        B=B[:,keep]-B[:,j,None]*r[None,keep]
        eq=eq[:,keep]-eq[:,j,None]*r[None,keep]
        assert max(abs(eq).max(initial=0),abs(B).max(initial=0))<10000
    assert not np.any(D[list(bits(ALL^u))]@B)
    return B

# Precompute small physical patch moves once. A negative patch is
# lex-decreasing in the SAME vertex order in every boundary class.
adj=[]
for k in inner:
    i,j=P[k]
    adj.append(sum(1<<l for l,t in enumerate(inner) if (P[t][0]-i,P[t][1]-j) in dirs))
patch={1<<i for i in range(21)}
patches=[]
for k in range(1,10):
    patches.extend(sorted(patch))
    nxt=set()
    for m in patch:
        nb=0
        for i in bits(m): nb|=adj[i]
        nxt.update(m|(1<<i) for i in bits(nb&~m))
    patch=nxt
pm=np.array(patches,dtype=np.int32)
ZZ=((pm[:,None]>>np.arange(21))&1).astype(np.int8)
pr=(ZZ@D.astype(np.int8).T)
def colmask(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def coltable(Z):
    return [colmask(r) for r in Z.T]
nonzero=coltable(pr!=0)
def patch_sample(u,cap):
    ok=(1<<len(pm))-1
    for i in bits(ALL^u): ok&=~nonzero[i]
    out=[]
    while ok and len(out)<cap:
        z=ok&-ok
        out.append(z.bit_length()-1)
        ok-=z
    return np.array(out,dtype=np.intp)
def prim(v):
    g=gcd(*v)
    return tuple(x//g for x in v)
def grid(d,mode):
    if mode==1 and d<=12:
        V=((np.arange(1,1<<d,dtype=np.int32)[:,None]>>np.arange(d))&1).astype(np.int16)
        return np.vstack((V,-V))
    if mode==2 and d<=10:
        V=(np.arange(3**d,dtype=np.int32)[:,None]//(3**np.arange(d))%3-1).astype(np.int16)
        return V[np.any(V,axis=1)]
    V=[]
    for k in range(1,4):
        for js in combinations(range(d),k):
            for vs in product((-1,1),repeat=k):
                z=[0]*d
                for j,v in zip(js,vs): z[j]=v
                V.append(z)
    return np.array(V,dtype=np.int16)

def check(q,d):
    u=close(q)
    B=kernel(u)
    if B.shape[1]!=d: return "dimension mismatch"
    A=D@B
    assert max(np.max(abs(A)),np.max(abs(B)))*d<30000
    groups={}
    for i,r in enumerate(A):
        if np.any(r): groups.setdefault(tuple(map(int,r)),[]).append(i)
    N=tuple(groups)
    rep=np.array([groups[v][0] for v in N])
    T=np.array(N,dtype=np.int16)
    cls=[[-lit(i,1)] for i in bits(ALL^u)]
    cls += [[lit(i,1) for i in bits(walls[s][j]&u)] for s,m in enumerate(q) for j in bits(m)]
    top=168
    def new():
        nonlocal top
        top+=1
        return top
    def conjunction(ls):
        if len(ls)==1: return ls[0]
        f=new()
        for l in ls: cls.append([-f,l])
        cls.append([f]+[-l for l in ls])
        return f
    level=np.array([[conjunction([lit(i,k) for i in groups[v]]) for v in N] for k in (1,2)])
    # For a full-dimensional fiber, a real displacement toward a generic
    # relative-interior point strictly increases every nonconstant tight row.
    # Encode signs of its evaluation on normals, slopes AND vertex heights.
    # For each exact signed relation a+b=c, signs cannot be (+,+,-) or (-,-,+).
    HB=np.zeros((45,d),dtype=np.int64)
    HB[inner]=B
    extra=set()
    for k,(i,j) in enumerate(P):
        for t in (0,1,2):
            x,y=dirs[t]; l=idx.get((i+x,j+y))
            if l is not None: extra.add(tuple(map(int,HB[l]-HB[k])))
    extra.update(tuple(map(int,b)) for b in B)
    extra.update(N)
    extra.discard((0,)*d)
    rad=1+16*max(abs(x) for v in extra for x in v)
    def code(v): return sum(x*rad**j for j,x in enumerate(v))
    signed={}
    for v in sorted(extra):
        x=code(prim(v))
        if x not in signed:
            f=new()
            signed[x],signed[-x]=f,-f
    for i,v in enumerate(N): cls.append([int(level[0,i]),signed[code(prim(v))]])
    ks=[x for x in signed if x>0]
    for i,x in enumerate(ks):
        for y in ks[:i]:
            for n,m in ((1,1),(2,1),(1,2)):
                for s in (1,-1):
                    z=n*x+s*m*y
                    f=signed.get(z)
                    if f is None: continue
                    a,b=signed[x],s*signed[y]
                    cls.extend(([-a,-b,f],[a,b,-f]))
    # Include a few hundred cheap exact moves in the first solve. More are
    # separated as needed. Deduplicate physical moves before counting them.
    chosen=patch_sample(u,320)
    flags=[]
    def forbid(y):
        js=np.flatnonzero(y>0)
        return (-level[y[js]-1,js]).tolist()
    for j in chosen:
        y=pr[j,rep]
        cls.append(forbid(y))
        f=new()
        cls.append(forbid(-y)+[f])
        flags.append(f)
    if len(flags)>2:
        cls.extend(CardEnc.atmost(flags,bound=2,top_id=top,encoding=EncType.seqcounter).clauses)
    def lib(m):
        V=grid(d,m)
        Y=-(V@T.T)
        ok=Y.max(axis=1)<=2
        V,Y=V[ok],Y[ok]
        Z=V@B.astype(np.int16).T
        neg=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]<0
        oo=np.argsort(np.sum(Y>0,axis=1)+np.sum(Y==2,axis=1),kind="stable")
        Y=Y[oo]
        return Y,colmask(neg[oo]),coltable(Y>0),coltable(Y>=2)
    mode=0
    with Solver(name='g4',bootstrap_with=base+cls) as sol:
        for it in range(220):
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None: return "SAT budget"
            if not res: return "excluded"
            md=np.array(sol.get_model())
            s=(md[level[0]-1]>0).astype(np.int16)+(md[level[1]-1]>0)
            while True:
                if mode==0: Y,neg,one,two=lib(1); mode=1
                av=(1<<len(Y))-1
                for j in np.flatnonzero(s==0): av&=~one[j]
                for j in np.flatnonzero(s==1): av&=~two[j]
                down=av&neg
                if down:
                    for k,j in enumerate(bits(down)):
                        sol.add_clause(forbid(Y[j]))
                        if k==23: break
                    diag["lex batches"]+=1
                    break
                if av.bit_count()>=3:
                    itv=bits(av)
                    f=np.maximum(Y[next(itv)],Y[next(itv)])
                    for k,j in enumerate(itv):
                        sol.add_clause(forbid(np.maximum(f,Y[j])))
                        if k==11: break
                    diag["four-hive batches"]+=1
                    break
                if mode==2 or d>10: return "relaxation survives"
                Y,neg,one,two=lib(2); mode=2
                diag["ternary expansions"]+=1
        return "iteration budget"

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
ps=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
print("Global library:",len(pm),"connected physical patches, each with both signs.",flush=True)
for d in (21,20,19,18,17,16,15,14,13,12,11,10,9):
    pats=[p for p in ps if 21-sum(C[m] for m in p)==d]
    order=range(min(8,len(pats))) if d>=10 else range(1742,len(pats))
    stats,diag=Counter(),Counter()
    residual=[]
    last=None
    for no in order:
        if monotonic()-start>252: break
        last=no
        p=pats[no]
        status=check(p,d)
        if status!="excluded" and len(set(p))==3:
            status=check((p[0],p[2],p[1]),d)
        stats[status]+=1
        if status!="excluded": residual.append((no,p,status))
        if sum(stats.values())%1500==0:
            print("dimension",d,"last index",no,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    print("Dimension",d,"tested",sum(stats.values()),"last index",last,"results",dict(stats),
          "refinements",dict(diag),"residual count",len(residual),"first residuals",residual[:18],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>252: break
```
