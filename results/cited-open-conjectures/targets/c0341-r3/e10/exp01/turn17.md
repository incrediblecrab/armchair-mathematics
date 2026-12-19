```python
import itertools as it
import math, time
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

# Transfer actual expanded-graph dual weights, not merely an affine bound
# on the terminal LP: a new unit edge can invalidate a maximizing mask.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
S=1-2*B; D=B[:,u]^B[:,v]
OR=B[:,u]|B[:,v]; AND=B[:,u]&B[:,v]
def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(sorted(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])))
        return
    for z in G[b]:
        if z>a and z not in path and all(z not in G[j] for j in path[1:-1]):
            yield from holes(path+[z])
h=Solver(name="cadical195"); h.add_clause([1]); top=1
def new():
    global top
    top+=1
    return top
def add(*aa):
    a=set(map(int,aa))
    if 1 not in a:
        a.discard(-1); h.add_clause(sorted(a))
@lru_cache(None)
def and0(a):
    if -1 in a or any(-i in a for i in a): return -1
    a=tuple(z for z in a if z!=1)
    if not a: return 1
    if len(a)==1: return a[0]
    z=new()
    for i in a: add(-z,i)
    add(z,*[-i for i in a])
    return z
def conj(*a): return and0(tuple(sorted(set(a))))
def disj(*a): return -conj(*[-i for i in a])
q=[[new() for _ in range(3)] for e in E]
for a,b,c in q: add(a,-b); add(b,-c)
U=[c for a,b,c in q]
for lits,k in ((U,8),([-a for a in U],25)):
    cn=CardEnc.atmost(lits,k,top_id=top,encoding=1)
    top=cn.nv; h.append_formula(cn.clauses)
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=3*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -q[t-1][r] if t>0 else q[-1-t][2-r]
    m=len(ts)//2; a,b=ts[:m],ts[m:]; z=new()
    for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
        add(-z,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
        add(z,-le(a,k),-le(b,r-k))
    return z
rows=[]; lits=[]
for c in (c for a in G for c in holes([a])):
    for r in range(1,len(c)+1,2):
        for f in it.combinations(c,r):
            ts=tuple(-i-1 if i in f else i+1 for i in c); base=2*len(c)-r
            add(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            rows.append([int(i+1 in ts)-int(-i-1 in ts) for i in range(30)])
R=np.array(rows); neg=(R<0).sum(axis=1); l9,l11,l15=np.array(lits).T
for i in range(30): add(-q[i][0],q[i][2],*l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        add(-q[i][0],q[i][2],-q[j][0],q[j][2],*l9[a==1],*l11[a==2])
for d in D[:2048]:
    k=neg+R@d
    add(*(U[i] for i in np.flatnonzero(d==0)),*l11[k==3],*l15[k==5])

# Reachability in the parity cover of the unit skeleton. A fatal witness
# consists of unit arcs plus one nonunit arc of cost <=4, or two of cost 2.
Z=[[[1 if a==b else -1,U[ix[tuple(sorted((a,b)))]] if G.has_edge(a,b) else -1]
    for b in range(12)] for a in range(12)]
for k in range(12):
    Z=[[[disj(Z[a][b][s],conj(Z[a][k][0],Z[k][b][s]),
                          conj(Z[a][k][1],Z[k][b][s^1])) for s in (0,1)]
        for b in range(12)] for a in range(12)]
# In eligible skeletons a repeated core vertex on a unit-only path can
# be removed without changing parity, since the skeleton is bipartite.
short=[(-q[i][0],conj(q[i][1],-U[i])) for i in range(30)]
bad=[]
for i,(a,b) in enumerate(E):
    mid=conj(q[i][0],-q[i][1])
    for s in (0,1):
        bad.append(conj(Z[a][b][s^1],disj(mid,short[i][s])))
    for j,(c,d) in enumerate(E[:i]):
        for s,t in it.product(range(2),repeat=2):
            want=1^s^t
            path=disj(*(conj(Z[a][x][z],Z[b][y][z^want])
                        for x,y in ((c,d),(d,c)) for z in (0,1)))
            bad.append(conj(short[i][s],short[j][t],path))
add(*bad)

def ints(xx):
    ff=[F(float(z)).limit_denominator(10**6) for z in xx]
    g=math.lcm(*(z.denominator for z in ff))
    return g,np.array([int(g*z) for z in ff],dtype=object)
def weights(p):
    rhs=np.r_[2*p,9-2*p]
    ids=np.flatnonzero(np.all(AND[:,p==4]==0,axis=1))
    V=np.r_[D[ids].T,(1-D[ids]).T]
    r=linprog(-np.ones(len(ids)),A_ub=V,b_ub=rhs,A_eq=S[ids].T,b_eq=np.ones(12),method="highs")
    assert r.success
    j=np.flatnonzero(r.x>1e-9); den,x=ints(r.x[j])
    assert min(x)>=0 and all(S[ids[j]].T@x==den) and all(V[:,j]@x<=rhs*den)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S[ids]@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),den)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    a=2*y[:12].copy(); w=y[12:]
    for i,(b,c) in enumerate(E):
        for j in (b,c): a[j]+=w[i]+w[30+i]
    a=np.maximum(a,0); even=2*w[:30]; odd=2*w[30:]
    odd[p==4]=0
    z=np.r_[a,even,odd]
    g=math.gcd(*map(int,z))
    return 2*T/(T-1),tuple(int(i)//g for i in z)
def objective(p,w):
    a=np.array(w[:12]); e=np.array(w[12:42]); o=np.array(w[42:])
    rhs=np.r_[2*p,9-2*p]
    W=int(sum(a)+(rhs-1)@np.r_[e,o])
    ids=np.flatnonzero(np.all(AND[:,p==4]==0,axis=1))
    ends=B[ids][:,u]+B[ids][:,v]
    vals=B[ids]@a+((rhs-np.c_[ends,ends])//2)@np.r_[e,o]
    j=int(np.argmax(vals))
    return W,int(vals[j]),int(ids[j])

def scorer(w):
    a=np.array(w[:12]); e=np.array(w[12:42]); o=np.array(w[42:])
    c=e-o
    # W=2K+W0. For a feasible terminal mask its optimal independent
    # weight is K+am[mask]. Only positive-weight terminals need be chosen.
    base=int(4*sum(o)+sum(c)+3*sum(np.minimum(c,0)))
    W0=int(sum(a)-sum(e)); am=B@a-OR@e-AND@o
    ids=np.flatnonzero(np.all(B[:,a==0]==0,axis=1))
    groups={}
    for m in ids:
        edges=tuple(U[i] for i in np.flatnonzero(AND[m]))
        groups[edges]=max(groups.get(edges,-10**15),int(am[m]))
    terms=sorted([(abs(int(y)),l if y>0 else -l) for i,y in enumerate(c) if y for l in q[i]],reverse=True)
    suffix=[0]*(len(terms)+1)
    for i in reversed(range(len(terms))): suffix[i]=suffix[i+1]+terms[i][0]
    @lru_cache(None)
    def lim(i,b):
        if b<0: return -1
        if b>=suffix[i]: return 1
        w,l=terms[i]; f=lim(i+1,b); t=lim(i+1,b-w)
        if f==t: return f
        return disj(conj(-l,f),conj(l,t))
    def higher(r):
        N,H=r.numerator,r.denominator
        gate=new()
        for edges,z in groups.items():
            b=(H*W0-N*z-1)//(N-2*H)-base
            add(-gate,*edges,lim(0,b))
        return gate
    return higher
def minodd(p):
    d=np.full((24,24),999); np.fill_diagonal(d,0)
    for x in (0,12):
        for y,w in ((x,2*p),(12-x,8-2*p)):
            d[u+x,v+y]=w; d[v+x,u+y]=w
    for j in range(24): d=np.minimum(d,d[:,j,None]+d[j,None,:])
    return int(d[np.arange(12),np.arange(12)+12].min())
def model():
    m=set(h.get_model())
    p=np.array([1+sum(l in m for l in z) for z in q])
    L=2*(R@p)+9*neg
    assert min(L)>=9 and 5<=sum(p==4)<=8 and minodd(p)<5
    for d in D[:2048][np.all(D[:2048,p==4],axis=1)]: assert min(2*(R@(p-d))+7*neg)<7
    return p

queue=deque(["123421144244123221424442324443","432434111134112233132212414344",
             "332111344344331323434123411142","123121141242123211424443324313",
             "444422131231131334333221233133","411411321311214324413114341114"])
visited=set(); directions=set(); stats=Counter(); hist=Counter(); outcomes=Counter(); best=F(0)
while queue and len(directions)<75 and time.monotonic()-start<225:
    key=queue.popleft()
    if key in visited: continue
    visited.add(key)
    p=np.array(list(map(int,key))); chi,w=weights(p)
    W,A,m=objective(p,w)
    assert F(W,A)==chi
    if w in directions: continue
    directions.add(w); higher=scorer(w)
    for target in (F(7,3),F(30,13),F(23,10),F(16,7),F(9,4)):
        gate=higher(target); h.conf_budget(6000)
        ans=h.solve_limited(assumptions=[gate])
        outcomes[str(target),"SAT" if ans else "UNSAT" if ans is False else "budget"]+=1
        if ans:
            for j in range(4):
                p1=model(); k1="".join(map(str,p1)); W,A,m=objective(p1,w)
                assert F(W,A)>target
                exact,w1=weights(p1); assert exact>=F(W,A)
                hist[str(exact)]+=1
                if k1 not in visited: queue.append(k1)
                if exact>best:
                    best=exact; L,H,n=objective(p1,w1); assert F(L,H)==exact
                    print("record",k1,str(exact),"source",key,"transferred W,A",W,A,
                          "optimal W,A,mask",L,H,n,"terminal weights",w1[:12],
                          "positive path weights",[(i,z) for i,z in enumerate(w1[12:]) if z],flush=True)
                add(-gate,*[-l if l in h.get_model() else l for row in q for l in row])
                if j==3 or time.monotonic()-start>225: break
                h.conf_budget(1800)
                if not h.solve_limited(assumptions=[gate]): break
            add(-gate)
            break
        add(-gate)
    if best>F(7,3): break
print("transfer directions",len(directions),"source profiles",len(visited),
      "exact search statuses",dict(outcomes),"unrestricted optima at hits",dict(hist),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
