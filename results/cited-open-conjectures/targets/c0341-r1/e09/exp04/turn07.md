```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[v]="1"
from itertools import combinations
from functools import lru_cache, reduce
from collections import Counter
from fractions import Fraction as Q
from math import lcm,gcd
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from pysat.solvers import Solver

start=time.monotonic()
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

def expansion(m,t):
    g=nx.Graph()
    g.add_nodes_from(range(26)); paths={}
    for i,(a,b) in enumerate(E):
        if m>>i&1: g.add_edge(a,b); continue
        for ell in ((2,5) if t>>i&1 else (4,3)):
            q=list(range(len(g),len(g)+ell-1))
            nx.add_path(g,[a,*q,b]); paths[i,ell]=q
    return g,paths
def oddg(g):
    h=nx.Graph()
    for u,v in g.edges():
        h.add_edge((u,0),(v,1)); h.add_edge((u,1),(v,0))
    return min((nx.single_source_shortest_path_length(h,(u,0)).get((u,1),10**9)
                for u in g if (u,0) in h),default=10**9)

# Extract the nonzero dual support of the 29/12 record and certify it
# independently, directly on its vertices rather than with terminal inequalities.
m=int("18d689f44599aca79e",16)
t=0
for c in C[3]:
    s=c&~m
    if s.bit_count()==1: t|=s
g,paths=expansion(m,t)
w=dict(enumerate([1,1,0,0,1,0,1,1,0,1,2,1,1,1,1,0,0,1,1,0,0,1,1,1,1,1]))
for key in [(6,2),(16,5),(40,5),(69,2)]:
    w.update(dict.fromkeys(paths[key],1))
pos=sorted(v for v in w if w[v])
small=nx.relabel_nodes(g.subgraph(pos),{v:i for i,v in enumerate(pos)},copy=True)
w=[w[u] for u in pos]
assert nx.check_planarity(small)[0]
cl=list(nx.find_cliques(nx.complement(small)))
alpha=max(sum(w[u] for u in I) for I in cl)
cl=[I for I in cl if sum(w[u] for u in I)==alpha]
assert (sum(w),alpha)==(29,12)
A=np.array([[int(v in I) for I in cl] for v in range(len(small))],dtype=int)
b=np.full(len(small),12)
r=milp(np.zeros(len(cl)),integrality=np.ones(len(cl)),bounds=Bounds(0,29),
       constraints=LinearConstraint(A,b,b),options={"time_limit":3.0})
if r.x is not None and np.array_equal(A@np.rint(r.x).astype(int),b):
    x=list(map(Q,np.rint(r.x).astype(int).tolist()))
else:
    r=linprog(np.zeros(len(cl)),A_eq=A,b_eq=b,method="highs-ds")
    assert r.success
    x=[Q(float(z)).limit_denominator(10**6) for z in r.x]
assert min(x)>=0 and sum(x)==29 and all(sum(x[j] for j in np.flatnonzero(row))==12 for row in A)
den=lcm(*(z.denominator for z in x))
print("record positive support: sorted edges",sorted(edge(a,b) for a,b in small.edges()),
      "weights",w,"g",oddg(small),"alpha_w",alpha,"maximum weighted independent sets",len(cl),
      "exact palette",(29*den,12*den),"color classes (vertex mask, multiplicity)",
      [(hex(sum(1<<v for v in I)),int(z*den)) for I,z in zip(cl,x) if z],flush=True)

def independent_k(A,k):
    def visit(P,t,k):
        if not k:
            yield t; return
        while P.bit_count()>=k:
            b=P&-P; P^=b
            yield from visit(P&~A[b.bit_length()-1],t|b,k-1)
    return visit(V,0,k)

def descendants(root):
    assert all(c&root!=c for c in C[3]+C[5])
    A=adj(root)
    assert next(independent_k(A,12),None) is None
    K=0
    for t in independent_k(A,11):
        for v in bits(V^t):
            x=A[v]&t
            if x and x&(x-1)==0: K|=1<<idx[edge(v,x.bit_length()-1)]
    cuts=set()
    for t in independent_k(adj(K),12):
        c=sum(1<<idx[(a,b)] for a,b in combinations(bits(t),2) if (a,b) in idx)&root
        assert c and not c&K
        cuts.add(c)
    minimal=[]
    for c in sorted(cuts,key=int.bit_count):
        if all(z&c!=z for z in minimal): minimal.append(c)
    R=root^K; s=R; out=set()
    while True:
        if all(s&c!=c for c in minimal): out.add(root^s)
        if not s: return out
        s=(s-1)&R

tabs=[]
for d in range(6):
    for sign in (-1,1):
        for flip in range(2):
            p=[(d+sign*i)%6 for i in range(6)]+[6+flip,7-flip]
            p += [mid[edge(p[a],p[b])] for a,b in core]
            q=[idx[edge(p[a],p[b])] for a,b in E]; rows=[]
            for j in range(9):
                z=[0]*256
                for s in range(1,256): z[s]=z[s&(s-1)]|1<<q[8*j+(s&-s).bit_length()-1]
                rows.append(z)
            tabs.append(rows)
@lru_cache(None)
def canonical(m):
    a=m.to_bytes(9,'little')
    orb={sum(r[x] for r,x in zip(T,a)) for T in tabs}
    return min(orb),len(orb)

def geometry(m):
    miss=ALL^m; lo=hi=0; exc=[]
    for c in C[3]:
        t=c&miss
        assert t
        if t.bit_count()==1: lo|=t
        if t.bit_count()==2: exc.append(t)
    for c in C[4]:
        t=c&miss
        if t.bit_count()==1: hi|=t
    assert all(c&miss for c in C[5])
    for t in exc:
        assert t&lo!=t
        if t&lo: hi|=t&~lo
    assert not lo&hi
    f=miss&~(lo|hi)
    exc=[t for t in exc if t&f==t]
    A=[0]*72
    for t in exc:
        u,v=bits(t); A[u]|=1<<v; A[v]|=1<<u
    @lru_cache(None)
    def count(s):
        if not s: return 1
        v=max(bits(s),key=lambda j:(A[j]&s).bit_count())
        if not A[v]&s: return 1<<s.bit_count()
        r=s^(1<<v)
        return count(r)+count(r&~A[v])
    return lo,hi,f,exc,count(f)

def rational_fallback(m,t):
    A=adj(m); raw=[]
    def visit(p,s):
        raw.append(s)
        while p:
            b=p&-p; p^=b
            visit(p&~A[b.bit_length()-1],s|b)
    visit(V,0)
    raw=np.array(raw,dtype=np.int64)
    D=((raw[:,None]>>np.arange(26))&1).astype(np.int8)
    sizes=D.sum(axis=1); cols=np.flatnonzero((sizes>=10)|(sizes<=1))
    miss=list(bits(ALL^m)); n=len(miss)
    u,v=np.array([E[i] for i in miss]).T
    D=np.ascontiguousarray(np.column_stack((D,D[:,u]*D[:,v])))
    B=D.astype(float)
    e=np.array([1 if t>>i&1 else 2 for i in miss]); o=3-e
    h=np.r_[2,np.ones(26,dtype=int)]; rhs=np.r_[-np.ones(n,dtype=int),np.zeros(n,dtype=int)]
    for _ in range(250):
        sub=D[cols]; k=len(cols)
        H=np.empty((27,k+1),np.int8); H[0]=1;H[0,-1]=-1
        H[1:,:k]=sub[:,:26].T; H[1:,-1]=0
        J=np.empty((2*n,k+1),np.int8)
        J[:n,:k]=-sub[:,26:].T; J[n:,:k]=sub[:,26:].T
        J[:n,-1]=-e; J[n:,-1]=-o
        r=linprog(np.r_[np.zeros(k),1],A_eq=H,b_eq=h,A_ub=J,b_ub=rhs,method='highs-ds')
        assert r.success
        y=r.eqlin.marginals; z=r.ineqlin.marginals
        score=B@np.r_[y[1:],z[n:]-z[:n]]+y[0]
        if max(score)<2e-8: break
        score[cols]=-np.inf
        good=np.flatnonzero(score>1e-8)
        if len(good)>50: good=good[np.argpartition(score[good],-50)[-50:]]
        assert len(good)
        cols=np.union1d(cols,good)
    else: raise ArithmeticError("pricing did not converge")
    supp=np.flatnonzero(r.x>1e-10)
    qq=lambda x:Q(float(x)).limit_denominator(10**6)
    sol=[qq(r.x[i]) for i in supp]; den=lcm(*(q.denominator for q in sol))
    a=np.array([int(q*den) for q in sol],dtype=object)
    assert min(a)>=0 and all(H[:,supp]@a==h.astype(object)*den) and all(J[:,supp]@a<=rhs.astype(object)*den)
    assert supp[-1]==k
    ratio=2+sol[-1]
    if ratio<=Q(5,2):
        overlap=D[cols[supp[:-1]],26:].T@a[:-1]
        zero=sum(1<<i for i,j in zip(miss,overlap) if 2*j<den)
        two=sum(1<<i for i,j in zip(miss,overlap) if 2*j>den)
        return zero,two
    w=[qq(q) for q in y[1:]]; p=[qq(-q) for q in z]
    for j,i in enumerate(miss):
        u,v=E[i]; w[u]+=p[j]; w[v]+=p[j]
    den=lcm(*(q.denominator for q in w+p))
    W=[int(q*den) for q in w+p]; div=reduce(gcd,W)
    W=[q//div for q in W]; assert min(W)>=0
    a=W[:26]; p=W[26:]; b=[]; K=0; total=sum(a); pathweights=[]
    for j,i in enumerate(miss):
        u,v=E[i]; s,h=int(e[j]),int(o[j]); p0,p1=p[j],p[n+j]
        a[u]-=p0; a[v]-=p0; b.append(p0-p1)
        K+=s*p0+h*p1; total+=(2*s-1)*p0+2*h*p1
        pathweights.extend([(i,2*s,p0),(i,2*h+1,p1)])
    weights=K+D@np.array(a+b,dtype=object)
    alpha=int(max(weights)); assert Q(total,alpha)==ratio and 2*total>5*alpha
    g,_=expansion(m,t)
    assert nx.check_planarity(g)[0] and oddg(g)==7
    print("COUNTEREXAMPLE U,L",f"{m:018x}",f"{t:018x}","weights",W[:26],
          "internal path weights",[q for q in pathweights if q[2]],"W,alpha",total,alpha,
          "argmax",hex(int(raw[np.argmax(weights)])),flush=True)
    raise SystemExit

pairs=list(combinations(range(5),2))
X=lambda v,c:5*v+c+1
U=lambda i:131+3*i
L=lambda i:132+3*i
H=lambda i:133+3*i
S=Solver(name="g4"); add=S.add_clause
for v in range(26):
    for d in range(5): add([X(v,c) for c in range(5) if c!=d])
    for p in combinations(range(5),3): add([-X(v,c) for c in p])
add([X(0,0)]); add([X(0,1)])
for i,(u,v) in enumerate(E):
    for c in range(5): add([-U(i),-X(u,c),-X(v,c)])
    for c,d in pairs:
        add([-L(i),-X(u,c),-X(u,d),X(v,c),X(v,d)])
        add([-H(i),-X(u,c),-X(u,d),-X(v,c),-X(v,d)])
def read():
    z=set(S.get_model())
    P=[sum(1<<c for c in range(5) if X(v,c) in z) for v in range(26)]
    assert all(p.bit_count()==2 for p in P)
    zero=two=0
    for i,(u,v) in enumerate(E):
        h=(P[u]&P[v]).bit_count()
        if h==0: zero|=1<<i
        if h==2: two|=1<<i
    return zero,two

nfrac=0
def cover(m):
    global nfrac
    lo,hi,f,exc,n=geometry(m)
    fixed=[U(i) for i in bits(m)]+[L(i) for i in bits(lo)]+[H(i) for i in bits(hi)]
    for i in bits(m):
        u,v=E[i]
        if u==0:
            fixed += [X(v,2),X(v,3)]
            break
    F=list(bits(f))
    if S.solve(assumptions=fixed+[a for i in F for a in (L(i),H(i))]):
        z,b=read()
        assert m&~z==0 and not z&(lo|f) and not b&(hi|f)
        return n,1,0,len(F)
    names={i:j+1 for j,i in enumerate(F)}
    nw=nf=0
    with Solver(name='g3') as B:
        for i in F: B.add_clause([names[i],-names[i]])
        for t in exc: B.add_clause([-names[i] for i in bits(t)])
        while B.solve():
            pos=set(B.get_model()); t=sum(1<<i for i in F if names[i] in pos)
            asm=fixed+[L(i) if t>>i&1 else H(i) for i in F]
            if S.solve(assumptions=asm):
                z,b=read()
                for i in F:
                    if not (z|b)>>i&1:
                        asm.append(H(i) if t>>i&1 else L(i))
                for i in bits((z|b)&f):
                    q=H(i) if t>>i&1 else L(i)
                    if S.solve(assumptions=asm+[q]): asm.append(q)
                assert S.solve(assumptions=asm)
                z,b=read(); assert m&~z==0
                nw+=1
            else:
                print("fractional fallback",f"{m:018x}",f"{lo|t:018x}",flush=True)
                z,b=rational_fallback(m,lo|t); nf+=1; nfrac+=1
            assert not z&(lo|t) and not b&(hi|(f^t))
            B.add_clause([names[i] for i in bits(z&f)]+[-names[i] for i in bits(b&f)])
    return n,nw,nf,len(F)

roots="""18bc56f8165ac6d993 1929c9f44d0d979cad 18d689f44599aca79e
1945263b0ef2899a79 0654252a4b52eabb9d 3d2534b11f22d599d9
1f2528b294f6cd9e66 146ca9f34eb6dac6b5 146a39e25e9aca56b6
1e1d9ab195eac5b67a 0643b8059cddeaa5ca 1ad619f44591aca79e""".split()
certs={}; copies={}; labeled=set(); complete=True
for text in roots:
    family=descendants(int(text,16))
    total=checked=0
    for m in sorted(family):
        key,o=canonical(m)
        if key not in certs:
            if time.monotonic()-start>267:
                complete=False; break
            certs[key]=cover(key); copies[key]=o
        labeled.add(m)
        total+=certs[key][0]; checked+=1
    print("root",text,"seeds_checked",checked,"of",len(family),"eligible pairings covered",total,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not complete: break
print("complete",complete,"distinct labeled seeds in original union",len(labeled),
      "pairings in original union",sum(certs[canonical(m)[0]][0] for m in labeled),
      "unit classes",len(certs),"pairings over unit representatives",sum(v[0] for v in certs.values()),
      "labeled unit masks after host symmetries",sum(copies.values()),
      "labeled pairings after host symmetries",sum(copies[k]*v[0] for k,v in certs.items()),
      "single terminal coloring sufficed",sum(v[1]==1 and not v[2] for v in certs.values()),
      "largest witness count",max(v[1]+v[2] for v in certs.values()),
      "largest free set",max(v[3] for v in certs.values()),
      "required rational fallback",nfrac,flush=True)
S.delete()
```
