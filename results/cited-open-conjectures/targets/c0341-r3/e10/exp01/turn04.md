```python
import itertools as it, time, math
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc
from scipy.optimize import linprog

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(a,b): return ix[tuple(sorted((a,b)))]
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
def cycles(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b] and path[1]<b:
        yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
    if len(path)<6:
        for j in G[b]:
            if j>a and j not in path: yield from cycles(path+[j])
C=[c for a in range(12) for c in cycles([a])]
ind=[c for c in C if G.subgraph({z for i in c for z in E[i]}).number_of_edges()==len(c)]
# Independently enumerate induced cycles without imposing a length cap.
def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b: yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
        return
    for j in G[b]:
        if j>a and j not in path and all(j not in G[h] for h in path[1:-1]):
            yield from holes(path+[j])
assert {tuple(sorted(c)) for c in ind}=={tuple(sorted(c)) for a in G for c in holes([a])}
autos=[[edge(f[a],f[b]) for a,b in E] for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
seen=set(); witnesses=[]
for c in sorted((c for c in C if len(c)==5),key=lambda c:c not in ind):
    for pat0 in [(2,4,4,4,4),(3,3,4,4,4)]:
        for pat in sorted(set(it.permutations(pat0))):
            w=tuple(sorted(zip(c,pat)))
            if w not in seen:
                orb={tuple(sorted((f[i],p) for i,p in w)) for f in autos}
                seen.update(orb); witnesses.append((w,len(orb)))
s=Solver(name="cadical195")
top=1
s.add_clause([1])
def new():
    global top
    top+=1
    return top
q=[[new() for j in range(3)] for e in E]
for a,b,c in q: s.add_clause([-b,a]); s.add_clause([-c,b])
units=[z[-1] for z in q]
for lits,k in [(units,8),([-a for a in units],25)]:
    cn=CardEnc.atmost(lits,k,top_id=top,encoding=1)
    top=cn.nv; s.append_formula(cn.clauses)
def clause(*args):
    if 1 not in args: s.add_clause([x for x in args if x!=-1])
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=3*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -q[t-1][r] if t>0 else q[-1-t][2-r]
    h=new(); m=len(ts)//2; a,b=ts[:m],ts[m:]
    for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
        clause(-h,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
        clause(h,-le(a,k),-le(b,r-k))
    return h
row=[]; lits=[]
for c in ind:
    c=sorted(c)
    for k in range(1,len(c)+1,2):
        for f0 in it.combinations(c,k):
            f=set(f0); base=2*len(c)-k
            ts=tuple(-(i+1) if i in f else i+1 for i in c)
            clause(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            row.append([1 if (i+1) in ts else -1 if -(i+1) in ts else 0 for i in range(30)])
R=np.array(row); l9,l11,l15=np.array(lits).T
def wide(h,*tails):
    a=set(h)
    for t in tails: a.update(t.tolist())
    a.discard(-1)
    if 1 not in a: s.add_clause(sorted(a))
for i in range(30):
    wide([-q[i][0],q[i][2]],l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        wide([-q[i][0],q[i][2],-q[j][0],q[j][2]],l9[a==1],l11[a==2])
neg=(R<0).sum(axis=1)
for d in D[:2048]:
    h=neg+R@d
    assert np.all(h%2==1)
    wide([units[i] for i in np.flatnonzero(d==0)],l11[h==3],l15[h==5])
def fix(i,p):
    return ([q[i][p-2]] if p>1 else [])+([-q[i][p-1]] if p<4 else [])
def check(p):
    L=2*(R@p)+9*neg
    assert min(L)>=9
    for i in np.flatnonzero((p==2)|(p==3)):
        assert np.any((R[:,i]!=0)&(L==9))
        for j in range(i):
            if p[j] in (2,3):
                for sg in (-1,1):
                    assert min(L-2*abs(R[:,i]+sg*R[:,j]))<9
    for d in D[:2048]:
        if np.all(d[p==4]): assert min(2*(R@(p-d))+7*neg)<7
def integers(a):
    f=[Q(float(x)).limit_denominator(10**6) for x in a]
    h=math.lcm(*(x.denominator for x in f))
    return h,np.array([int(h*x) for x in f],dtype=object)
def price(p):
    U=np.concatenate((D,1-D),axis=1).T
    rhs=np.r_[2*p,9-2*p]
    r=linprog(-np.ones(4096),A_ub=U,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert r.success
    ids=np.flatnonzero(r.x>1e-9); h,x=integers(r.x[ids])
    assert min(x)>=0 and all(S[ids].T@x==h) and all(U[:,ids]@x<=rhs*h)
    g,y=integers(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S@y[:12]+U.T@y[12:])>=g
    T=Q(int(sum(x)),h)
    assert T==Q(int(sum(y[:12])+rhs@y[12:]),g)
    return str(T),str(2*T/(T-1))
print("fatal pentagon orbits, labeled witnesses, signed inequalities, variables, clauses, setup seconds:",
      len(witnesses),len(seen),len(R),s.nof_vars(),s.nof_clauses(),round(time.monotonic()-start,2),flush=True)
for j,(w,n) in enumerate(witnesses):
    if time.monotonic()-start>225: break
    s.conf_budget(1800)
    t=time.monotonic()
    ans=s.solve_limited(assumptions=[x for i,p in w for x in fix(i,p)])
    if ans:
        m=set(s.get_model())
        p=np.array([1+sum(x in m for x in z) for z in q])
        check(p)
        print(j,w,n,"all partitions impossible: odd pentagon costs at most 4",
              "".join(map(str,p)),price(p),round(time.monotonic()-t,2),flush=True)
    else:
        print(j,w,n,"UNSAT" if ans is False else "budget",round(time.monotonic()-t,2),flush=True)
```

