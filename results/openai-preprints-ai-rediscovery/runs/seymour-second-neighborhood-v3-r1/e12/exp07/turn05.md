```python
import numpy as np
import networkx as nx
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from fractions import Fraction
from math import lcm

# Shorten the turn-4 certificate to a single connected Euler tour.
A = np.zeros((4,4),int)
for i,j in [(0,1),(0,3),(1,2),(2,0),(3,1),(3,2)]: A[i,j]=1
bits = np.array([[(s>>i)&1 for i in range(4)] for s in range(16)])
def rows(t):
    keep = np.array([(t>>i)&1 for i in range(3)]+[1])
    hit = (bits*keep)@A > 0
    return (bits[:,None,:]-((bits[:,None,:]==0)&
            (hit[:,None,:]|(bits[None,:,:]>0)))).reshape(256,4)
full,bare=rows(7),rows(0)
allow=full[:,3]==bare[:,3]
s,t=np.where(allow.reshape(16,16))
p=len(s)
out=np.eye(16,dtype=int)[s].T
inc=out-np.eye(16,dtype=int)[t].T
expose=np.array([rows(7^(1<<((h-1)%3)))[allow,h] for h in range(3)])
def lift(a):
    return np.pad(a,((0,0),(0,16)))
def con(a,lo,hi):
    return LinearConstraint(a,lo,hi)
Cs=[con(lift(inc),0,0),con(lift(full[allow].T),0,0),
    con(lift(expose),1,np.inf),
    con(np.c_[out,-70*np.eye(16)],-np.inf,0),
    con(np.c_[out,-np.eye(16)],0,np.inf),
    con(lift(np.ones((1,p))),3,70)]
word=None
for step in range(15):
    g=milp(np.r_[np.ones(p),np.zeros(16)],integrality=np.ones(p+16),
           bounds=Bounds(0,np.r_[np.full(p,70),np.ones(16)]),constraints=Cs,
           options={'time_limit':10})
    if g.x is None: break
    w=np.rint(g.x[:p]).astype(int)
    G=nx.MultiDiGraph()
    for i in np.flatnonzero(w):
        G.add_edges_from([(int(s[i]),int(t[i]))]*int(w[i]))
    if nx.is_strongly_connected(G):
        assert np.all(inc@w==0) and np.all(full[allow].T@w==0) and min(expose@w)>0
        word=[u for u,v in nx.eulerian_circuit(G)]
        print("cycle word (bitmasks of core outneighbors)",word,"length",len(word),
              "exposures",(expose@w).tolist(),flush=True)
        break
    comps=list(nx.strongly_connected_components(G))
    for C in comps:
        for i in C:
            for j in set(G)-C:
                z=np.zeros(p+16)
                z[:p]=np.isin(s,list(C))&~np.isin(t,list(C))
                z[p+i]=z[p+j]=-1
                Cs.append(con(z,-1,np.inf))
if word is None:
    G=nx.MultiDiGraph()
    for u,v,m in [(0,4,8),(0,8,2),(1,9,2),(2,11,2),(4,10,2),(4,11,6),(5,12,8),
                  (7,10,9),(8,1,2),(9,2,2),(10,0,2),(10,7,9),(11,5,8),(12,0,8)]:
        G.add_edges_from([(u,v)]*m)
    word=[u for u,v in nx.eulerian_circuit(G)]
    print("using length-70 certificate",flush=True)

def mat(E):
    return E-((E@E>0)&(E==0)).astype(int)
def sep(E):
    n=len(E); M=mat(E)
    D=[[j for j in range(n) if j>=3 or (T>>j)&1] for T in range(1,7)]
    K=np.cumsum([3]+list(map(len,D)))
    Z=np.zeros((K[-1]-3,K[-1]),int)
    for k,d in enumerate(D):
        a,b=K[k:k+2]
        Z[a-3:b-3,:3]=M[d,:3]
        Z[a-3:b-3,a:b]=mat(E[np.ix_(d,d)])
    g=linprog(np.ones(K[-1]),A_ub=-Z,b_ub=-np.ones(len(Z)),method='highs')
    if not g.success:
        assert g.status==2
        return None
    r=[Fraction(float(x)).limit_denominator(10000) for x in g.x]
    den=lcm(*(x.denominator for x in r))
    z=np.array([int(x*den) for x in r],dtype=object)
    assert min(z)>=0 and min(Z@z)>0
    return z[:3].tolist(), [[(j,int(x)) for j,x in zip(d,z[K[k]:K[k+1]]) if x]
                              for k,d in enumerate(D)]
n=4+len(word)
E=np.zeros((n,n),int)
E[:4,:4]=A
for i,b in enumerate(word):
    E[4+i,4+(i+1)%len(word)]=1
    E[4+i,:4]=bits[b]
def full_witness(E):
    d=np.arange(3,len(E))
    y=np.r_[0,np.ones(len(word),int)]
    return max(y@mat(E[np.ix_(d,d)]))<=0 and max(y@mat(E)[d,:3])<=0
assert full_witness(E) and sep(E) is not None
print("exact full witness and exact proper separation checked before adding a return arc",flush=True)
for h in range(4):
    for j in range(4,n):
        if E[j,h]: continue
        E[h,j]=1
        z=sep(E)
        if z is not None:
            assert full_witness(E) and nx.is_strongly_connected(nx.from_numpy_array(E,create_using=nx.DiGraph))
            print("STRONG GAIN, return arc",h,j,"prices and local multipliers",z,flush=True)
            break
        E[h,j]=0
    else: continue
    break
else:
    print("no single return arc retained separation")
```
