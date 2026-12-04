```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import gcd
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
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
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
stars,eq=[],[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        eq.append(z)
walls=[[sum(1<<l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(t for j,t in enumerate(ws) if not m>>j&1) for m in range(128)] for ws in walls]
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
def egcd(a,b):
    if not b: return abs(a),1 if a>0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
r2=[pack(r!=0) for r in R]
@lru_cache(maxsize=256)
def geom(u):
    rows=list(bits(ALL^u))
    E=D[rows].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        rr,cc=np.where(abs(E)==1)
        if len(rr):
            i,j=int(rr[0]),int(cc[0])
            r=E[i]*E[i,j]
            keep=np.arange(E.shape[1])!=j
            B=B[:,keep]-B[:,j,None]*r[None,keep]
            E=E[:,keep]-E[:,j,None]*r[None,keep]
        else:
            i=int(np.where(np.any(E!=0,axis=1))[0][0])
            nz=np.flatnonzero(E[i]); j=int(nz[0])
            for t in nz[1:]:
                a,b=int(E[i,j]),int(E[i,t])
                g,x,y=egcd(a,b)
                U=np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
                assert a*x+b*y==g
                for M in (E,B): M[:,[j,t]]=M[:,[j,t]]@U
            assert np.count_nonzero(E[i])==1
            E=np.delete(E,j,axis=1)
            B=np.delete(B,j,axis=1)
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert not np.any(A[rows])
    piv={}
    for i in rows:
        v=r2[i]
        while v:
            k=v.bit_length()
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    return A,B,42-len(piv)-B.shape[1]

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g>1 else tuple(v)
def dependence(N,zero):
    F={N[i]:1<<i for i in zero}
    while F:
        d=len(next(iter(F)))
        j=min(range(d),key=lambda j:sum(v[j]>0 for v in F)*sum(v[j]<0 for v in F))
        pp=[(v,m) for v,m in F.items() if v[j]>0]
        nn=[(v,m) for v,m in F.items() if v[j]<0]
        rest={v[:j]+v[j+1:]:m for v,m in F.items() if not v[j]}
        if len(pp)*len(nn)>2500: return -1
        for v,m in pp:
            for w,n in nn:
                t=primitive([-w[j]*v[i]+v[j]*w[i] for i in range(d) if i!=j])
                h=m|n
                if not any(t): return h
                opp=tuple(-x for x in t)
                if opp in rest: return h|rest[opp]
                old=rest.get(t)
                if old is None or h.bit_count()<old.bit_count(): rest[t]=h
        F=rest
    return 0

# Eagerly enumerate short positive relations among primitive, signed normals.
# The positional encoding is injective on all sums used here (no carry).
@lru_cache(maxsize=512)
def short_circuits(N):
    d=len(N[0])
    rad=max(abs(x) for v in N for x in v)
    base=1+16*rad
    key=[sum(x*base**j for j,x in enumerate(v)) for v in N]
    terms={}
    for i,x in enumerate(key): terms.setdefault(x,[]).append(1<<i)
    for i,x in enumerate(key):
        for j in range(i):
            y=key[j]
            for a,b in ((1,1),(1,2),(2,1)):
                k=a*x+b*y
                if k: terms.setdefault(k,[]).append((1<<i)|(1<<j))
    hits=set()
    for x,ls in terms.items():
        if x<=0 or -x not in terms: continue
        hits.update(a|b for a in ls for b in terms[-x])
    small=set()
    for h in sorted(hits,key=int.bit_count):
        if not any(sub in small for i in bits(h) for sub in
                   (h^(1<<i),*(h^(1<<i)^(1<<j) for j in bits(h) if i<j))):
            small.add(h)
    return tuple(small)

def lit(i,h): return 1+int(i)+(h-1)*84
basecls=[[-lit(i,2),lit(i,1)] for i in range(84)]
for a,b,c,d in eq:
    for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
        for x,y in product(range(3),repeat=2):
            lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
            for k in range(max(1,x+y-1),min(2,x+y)+1):
                basecls.append(lo+[lit(c,k),lit(d,x+y+1-k)])
@lru_cache(None)
def grid(d):
    from itertools import combinations
    rows=[]
    for k in range(1,min(3,d)+1):
        for js in combinations(range(d),k):
            for vs in product((-1,1),repeat=k):
                z=[0]*d
                for j,v in zip(js,vs): z[j]=v
                rows.append(z)
    return np.array(rows,dtype=np.int16)
def check(q,u,A,B):
    sg={}
    for i in np.flatnonzero(np.any(A,axis=1)):
        v=primitive(tuple(map(int,A[i])))
        sg.setdefault(v,[]).append(lit(i,1))
    N=tuple(sg)
    pos=[]
    top=168
    cls=[[-lit(i,1)] for i in bits(ALL^u)]
    for s,m in enumerate(q):
        for j in bits(m): cls.append([lit(i,1) for i in bits(walls[s][j]&u)])
    for group in sg.values():
        if len(group)==1: pos.append(group[0]); continue
        top+=1
        pos.append(top)
        for l in group: cls.append([-top,l])
        cls.append([top]+[-l for l in group])
    for h in short_circuits(N): cls.append([pos[i] for i in bits(h)])
    V=grid(A.shape[1])
    assert max(np.max(abs(A)),np.max(abs(B)))*3<30000
    Z=V@B.astype(np.int16).T
    Y=-(V@A.astype(np.int16).T)
    ok=np.max(Y,axis=1)<=2
    Z,Y=Z[ok],Y[ok]
    neg=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]<0
    order=np.argsort(np.sum(Y>0,axis=1)+2*np.sum(Y==2,axis=1),kind="stable")
    Y=Y[order]; neg=neg[order]
    obs=set()
    flags=[]
    def terms(j):
        return [-lit(k,int(Y[j,k])) for k in np.flatnonzero(Y[j]>0)]
    for j in range(min(90,len(Y))):
        obs.add(j)
        cl=terms(j)
        if not neg[j]:
            top+=1
            flags.append(top)
            cl.append(top)
        cls.append(cl)
    if len(flags)>2:
        enc=CardEnc.atmost(flags,bound=2,top_id=top,encoding=EncType.seqcounter)
        cls.extend(enc.clauses)
    with Solver(name='g4',bootstrap_with=basecls+cls) as sol:
        for it in range(180):
            sol.conf_budget(10000)
            res=sol.solve_limited()
            if res is None: return 'solver budget'
            if not res: return 'excluded'
            md=sol.get_model()
            val=np.array(md[:168])>0
            s=val[:84].astype(np.int16)+val[84:168]
            avail=np.flatnonzero(np.all(Y<=s,axis=1))
            down=[j for j in avail if neg[j]]
            if down:
                for j in down[:15]: sol.add_clause(terms(j))
                diag['lex cuts']+=1
                continue
            if len(avail)>=3:
                # Any three distinct moves suffice; learn several small upper sets.
                for j in range(2,min(len(avail),10)):
                    dem=Y[avail[[0,1,j]]].max(axis=0)
                    sol.add_clause([-lit(k,int(dem[k])) for k in np.flatnonzero(dem>0)])
                diag['four-hive cuts']+=1
                continue
            h=dependence(N,[i for i,f in enumerate(pos) if md[f-1]<0])
            if h<=0: return 'sparse relaxation survives' if h==0 else 'FM budget'
            sol.add_clause([pos[i] for i in bits(h)])
            diag['long circuits']+=1
        return 'iteration budget'

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
ps=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
six=[(3,127,127),(4,47,127),(4,55,127),(8,31,127),(8,43,127),(8,53,127),(8,54,127),(57,57,69),(65,127,127)]
for d in (6,7,8):
    pats=six if d==6 else [p for p in ps if 21-sum(C[m] for m in p)==d]
    stats,diag=Counter(),Counter()
    residual=[]
    for no,p in enumerate(pats):
        if monotonic()-start>252: break
        qs=[p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
        gs=[(q,close(q)) for q in qs]
        gs=[(q,u,*geom(u)) for q,u in gs]
        if any(proj<sum(m.bit_count() for m in p) for q,u,A,B,proj in gs):
            status='deficient projection'
        else:
            status='cap mismatch'
            for q,u,A,B,proj in gs:
                if A.shape[1]!=d: continue
                status=check(q,u,A,B)
                if status=='excluded': break
        stats[status]+=1
        if status not in ('excluded','deficient projection'): residual.append((no,p,status))
        if (no+1)%2000==0:
            print("stratum",d,"prefix",no+1,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    print("stratum",d,"tested",sum(stats.values()),"/",len(pats),"counts",dict(stats),
          "refinements",dict(diag),"residuals",residual[:80],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>252: break
```
