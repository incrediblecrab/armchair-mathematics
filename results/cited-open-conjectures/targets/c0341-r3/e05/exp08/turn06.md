```python
import itertools as it
import math, time
from fractions import Fraction as Q
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

E=sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
H={5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
special=(5,17,25)
exception=(42644804,42652996,42685764)
def mask_table(n,edges):
    m=np.arange(1<<n)
    X=np.array([(m>>i)&1 for i in range(n)])
    return np.vstack([np.ones(len(m),dtype=int),X]),np.array([X[u]*X[v] for u,v in edges])

# B=3, soft overlap allowance C=1. Optimize palette mass on each
# exceptional master, then certify the rational primal solution.
A,J=mask_table(12,E)
D=J*np.array([1 if l%2 else -1 for l in L])[:,None]
def core_bound(m):
    # Bound D*x <= q*(P-6) + correction; P=sum(x).
    f=np.array([(m>>i)&1 for i in range(30)])
    q=np.array([l//2 for l in L])
    c=f-np.array([0 if l%2 else 3 for l in L])
    for i in special: q[i]=4; c[i]=f[i]-2
    U=D-q[:,None]
    h=c-6*q
    V=np.flatnonzero(~np.any(D[(np.array(L)==1)&(f==0)]>0,axis=0))
    r=linprog(np.ones(len(V)),A_eq=A[1:,V],b_eq=np.full(12,3),
              A_ub=U[:,V],b_ub=h,method="highs-ds")
    assert r.success
    ids=V[r.x>1e-8]
    z=[Q(float(x)).limit_denominator(10000) for x in r.x if x>1e-8]
    den=math.lcm(*(x.denominator for x in z))
    v=np.array([int(x*den) for x in z],dtype=object)
    assert min(v)>=0 and all(A[1:,ids]@v==3*den) and all(U[:,ids]@v<=h*den)
    return sum(z)
P=max([Q(104,15)]+[core_bound(m) for m in exception])
print("exceptional masks, required core paths, exact feasible palette:",
      [(m,[i for i in range(30) if m>>i&1],str(core_bound(m))) for m in exception],
      "joint upper candidate",P,flush=True)

# Verify the extrapolated gadget cap at P: cover both endpoints of the
# full overlap interval exactly, with no inference from LP infeasibility.
p=P.numerator; den=P.denominator; b=3*den; c=den; s=p-2*b
ll=[1,2,1,1,1,1,5]
A0,J0=mask_table(6,[(0,1),(4,5),(1,2),(1,3),(4,2),(4,3),(2,3)])
AA=np.vstack([A0,A0[1]*A0[6]])
DD=J0*np.array([1 if l%2 else -1 for l in ll])[:,None]
h0=np.array([(l//2)*s-(0 if l%2 else b) for l in ll])
caps=[4*s-2*den+i*den for i in (0,1)]
cert=Counter()
for f in it.product(range(2),repeat=7):
    head,tail,ay,az,by,bz,g=f
    if not(g or ((ay or az) and (by or bz))): continue
    ch=int(head or tail or ((ay or by) and (az or bz)))
    hh=h0+c*np.array(f)
    for overlap in (0,caps[ch]):
        bb=np.array([p]+[b]*6+[overlap])
        r=linprog(np.zeros(64),A_eq=AA,b_eq=bb,A_ub=DD,b_ub=hh,method="highs-ds")
        assert r.success,(f,overlap)
        zz=[Q(float(x)).limit_denominator(100000) for x in r.x]
        dn=math.lcm(*(x.denominator for x in zz))
        z=np.array([int(x*dn) for x in zz],dtype=object)
        assert min(z)>=0 and all(AA@z==bb*dn) and all(DD@z<=hh*dn)
        cert[ch,overlap]+=1
print("exact soft gadget checks at joint upper:",dict(cert),flush=True)

G=nx.empty_graph(12); w0=[int(v not in (0,3)) for v in range(12)]
paths=[]; zs={}
for i,((u,v),l) in enumerate(zip(E,L)):
    path=[u]+list(range(len(w0),len(w0)+l-1))+[v]
    paths.append(path); w0.extend([int(i in H)]*(l-1)); nx.add_path(G,path)
for i in special:
    a,y,b=paths[i][1:4]; z=zs[i]=len(G)
    w0.extend([w0[y]]*5)
    G.add_edges_from(((a,z),(b,z))); nx.add_path(G,[y,z+1,z+2,z+3,z+4,z])

# Enumerate locally minimal charged-endpoint multisets for a given
# effective hitting mask. Each option retains its actual repaired edges.
def opts(ee,cc):
    opts={}
    for sz in range(1,len(cc)+1):
        for F in it.combinations(range(len(ee)),sz):
            if not all(any(i in row for i in F) for row in cc): continue
            if not all(any(set(row)&set(F)=={i} for row in cc) for i in F): continue
            edges=tuple(ee[i] for i in F)
            for pick in it.product(*edges):
                opts.setdefault(tuple(sorted(pick)),edges)
    keys=sorted(opts,key=lambda x:(len(x),x))
    keep={}
    for k in keys:
        if not any(t in keep for j in range(1,len(k)) for t in it.combinations(k,j)):
            keep[k]=opts[k]
    return list(keep.items())

def groups(m):
    ans=[]
    for i,path in enumerate(paths):
        need=(m>>i)&1
        if i not in special:
            if need:
                ee=list(zip(path,path[1:]))
                ans.append(opts(ee,[range(len(ee))]))
        else:
            u,a,y,b,t,v=path; z=zs[i]
            p=[y,z+1,z+2,z+3,z+4,z]
            ee=[(u,a),(b,t),(t,v),(a,y),(a,z),(b,y),(b,z)]+list(zip(p,p[1:]))
            cc=[[3,4,*range(7,12)],[5,6,*range(7,12)]]
            if need: cc += [[0,1,2,3,5],[0,1,2,4,6]]
            ans.append(opts(ee,cc))
    return ans

# Compact treewidth extended formulation of alpha(G,w)<=1.
n=len(G); adj=[set(G[v]) for v in range(n)]; rem=set(range(n))
order=[]; bag={}; children={i:[] for i in range(n)}
while rem:
    v=min(rem,key=lambda i:(sum(len(adj[i]-adj[j]-{j}) for j in adj[i]),len(adj[i]),i))
    S=bag[v]=sorted(adj[v]); order.append(v); rem.remove(v)
    for u in S: adj[u].update(set(S)-{u}); adj[u].remove(v)
rank={v:i for i,v in enumerate(order)}
offset={}; nvar=n
for v in order:
    offset[v]=nvar; nvar+=1<<len(bag[v])
    if bag[v]: children[min(bag[v],key=rank.get)].append(v)
rows=[]; rhs=[]; dp={}
for v in order:
    dp[v]=[]
    S=bag[v]
    for m in range(1<<len(S)):
        T={u for j,u in enumerate(S) if (m>>j)&1}
        branches=[]
        for inc in (0,1):
            if inc and any(G.has_edge(v,u) for u in T): continue
            U=T|({v} if inc else set())
            js=[(a,sum(1<<j for j,t in enumerate(bag[a]) if t in U)) for a in children[v]]
            row={offset[a]+j:1 for a,j in js}
            row[offset[v]+m]=-1
            if inc: row[v]=1
            rows.append(row); rhs.append(0); branches.append((inc,js))
        dp[v].append(branches)
roots=[v for v in order if not bag[v]]
rows.append({offset[v]:1 for v in roots}); rhs.append(1)
trip=[(i,j,x) for i,row in enumerate(rows) for j,x in row.items()]
ii,jj,xx=zip(*trip)
MM=coo_matrix((xx,(ii,jj)),shape=(len(rows),nvar)).tocsr()
def price(w):
    ts={}
    for v in order:
        ts[v]=[max(inc*w[v]+sum(ts[a][j] for a,j in js) for inc,js in br) for br in dp[v]]
    return sum(ts[v][0] for v in roots)
def integerize(w):
    z=[Q(float(x)).limit_denominator(100000) for x in w]
    den=math.lcm(*(t.denominator for t in z))
    v=[int(x*den) for x in z]
    g=math.gcd(*v)
    return [t//g for t in v]

rng=np.random.default_rng(20261204)
def choose(gr,w,randomize=False):
    FF=[]; charged=[]
    for group in gr:
        vals=[sum(w[j] for j in k) for k,e in group]
        mn=min(vals)
        ids=[t for t,val in enumerate(vals) if val==mn]
        t=rng.choice(ids) if randomize else ids[0]
        k,e=group[t]; FF+=list(e); charged+=list(k)
    return FF,charged

start=time.monotonic()
for m in exception:
    gr=groups(m)
    best=Q(0); arg=None; visits=set(); calls=0
    for attempt in range(500):
        if time.monotonic()-start>215: break
        w=(w0[:] if attempt%4==0 else
           [max(0,t+rng.uniform(-.45,.45)) for t in (w0 if attempt%4==1 else
             (arg[0] if arg and attempt%4==2 else rng.random(n)))])
        for step in range(10):
            F,k=choose(gr,w,True); key=tuple(sorted(k))
            if key in visits: break
            visits.add(key)
            d=np.full(n,3)
            for j in k: d[j]-=1
            obj=np.r_[-d-1e-6*rng.random(n),np.zeros(nvar-n)]
            res=linprog(obj,A_ub=MM,b_ub=rhs,method="highs-ds")
            assert res.success
            w=integerize(res.x[:n]); av=price(w)
            F,kk=choose(gr,w)
            cost=sum(min(w[u],w[v]) for u,v in F)
            assert cost==sum(w[j] for j in kk)
            value=Q(3*sum(w)-cost,av)
            assert value<=P,(value,P)
            calls+=1
            if value>best:
                best=value; arg=(w,av,F,cost)
            if best==P: break
        if best==P: break
    print("mask",m,"groups",[len(g) for g in gr],"LP searches",calls,
          "exact attained",best,"upper",P,"W,A,cost",sum(arg[0]),arg[1],arg[3],
          "F",arg[2],"w",arg[0],flush=True)
    if best==P: break
```
