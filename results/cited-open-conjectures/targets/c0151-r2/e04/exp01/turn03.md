```python
import itertools
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import minimize

# A shared reversal-symmetric Gram that gives equality on balanced K_{s,s,s}
# has the form (1-3b) uu' + b vv' + c(vo'+ov') + d oo'.
# Here u=(0,1,-1,0), v=(0,1,1,-2), o=(1,0,0,0).
# PSD requires 0 <= b <= 1/3, d >= 0, bd >= c^2.
rng = np.random.default_rng(59171)
polys, objects = [], []
def feed(tag,A,ws):
    A = np.asarray(A,dtype=np.int64)
    k = len(A)
    i,j = np.triu(A,1).nonzero()
    if not len(i):
        return
    q = 2*A[i]+A[j]
    assert not np.any(((q==3).astype(int) @ A)*(q==3))
    u,v,o = np.array([0,1,-1,0])[q],np.array([0,1,1,-2])[q],(q==0).astype(int)
    outer = lambda a,b: a[:,:,None]*b[:,None,:]
    U,V,O = outer(u,u),outer(v,v),outer(o,o)
    B = np.stack([U,V-3*U,outer(v,o)+outer(o,v),O],axis=1).reshape(len(i),-1)
    w = np.asarray(ws,dtype=np.int64)
    ew = w[:,i]*w[:,j]
    m,n = ew.sum(1),w.sum(1)
    ok = 18*m>4*n*n
    w,ew,m,n = w[ok],ew[ok],m[ok],n[ok]
    if not len(n):
        return
    X = (ew @ B).reshape(-1,4,k,k)
    X[:,0] += m[:,None,None]*A
    X = X*(np.sqrt(w[:,:,None]*w[:,None,:])/(m*n)[:,None,None])[:,None]
    X = X.reshape(-1,4,k*k)*1.5
    polys.extend(X @ X.transpose(0,2,1))
    pairs = list(itertools.combinations(range(k),2))
    mask = sum(int(A[a,b])<<h for h,(a,b) in enumerate(pairs))
    objects.extend((tag,k,mask,tuple(map(int,wi))) for wi in w)

for G in nx.graph_atlas_g():
    k = len(G)
    if k<2 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    A = nx.to_numpy_array(G,dtype=int)
    ws = np.vstack([np.ones(k,dtype=int),
                    rng.integers(1,7,(5,k)),np.rint(np.exp(rng.uniform(0,6,(8,k)))).astype(int)])
    feed("atlas",A,ws)

for s in (2,3,4,6,9):
    k = 3*s
    part = np.arange(k)//s
    for rep in range(90):
        A = (part[:,None]!=part[None,:]).astype(int)
        a,b = np.triu(A,1).nonzero()
        if rep%4==0:
            drop = rng.choice(len(a),rng.integers(1,2*s),replace=False)
        elif rep%4==1:
            drop = np.where(a%s==b%s)[0]
        elif rep%4==2:
            drop = np.where((a%s<2)&(b%s<2)&(rng.random(len(a))<.55))[0]
        else:
            drop = np.where(rng.random(len(a))<rng.uniform(.02,.30))[0]
        A[a[drop],b[drop]]=A[b[drop],a[drop]]=0
        ws = rng.integers(1,30,(7,k))
        ws[0]=1
        ws[1:4] += rng.integers(0,80,(3,3))[:,part]
        feed("tripartite-errors",A,ws)

for base in (nx.complement(nx.cycle_graph(7)),nx.wheel_graph(6),nx.mycielskian(nx.complete_graph(3)),nx.paley_graph(17).to_undirected()):
    A = nx.to_numpy_array(base,dtype=int)
    feed("other",A,np.vstack([np.ones(len(A),dtype=int),rng.integers(1,20,(80,len(A)))]))

P = np.asarray(polys)
def vals(z):
    p = np.r_[1.,z[:3]]
    return (P @ p) @ p
def exact_poly(obj):
    _,k,mask,w = obj
    A = np.zeros((k,k),dtype=object)
    for h,(i,j) in enumerate(itertools.combinations(range(k),2)):
        A[i,j]=A[j,i]=(mask>>h)&1
    m = 0
    M = np.zeros((4,k,k),dtype=object)
    for i,j in itertools.combinations(range(k),2):
        if not A[i,j]:
            continue
        ew=w[i]*w[j]
        m+=ew
        q=np.array(2*A[i]+A[j],dtype=int)
        u,v,o = [np.array(x,dtype=object)[q] for x in ([0,1,-1,0],[0,1,1,-2],[1,0,0,0])]
        U=np.outer(u,u)
        M+=ew*np.stack([U,np.outer(v,v)-3*U,np.outer(v,o)+np.outer(o,v),np.outer(o,o)])
    M[0]+=m*A
    T=M.reshape(4,-1)
    W=np.outer(np.array(w,dtype=object),w).flatten()
    return (T*W)@T.T,4*(m*sum(w))**2

z = np.array([1/6,0.,0.,1.02])
s0=vals(z)
active=set(np.argsort(s0)[-18:].tolist())
print("dense samples",len(P),"initial failures",sum(s0>1+1e-10))
for step in range(55):
    H=P[sorted(active)]
    def cs(x):
        b,c,d,t=x
        p=np.r_[1.,x[:3]]
        return np.r_[t-(H@p)@p, b*d-c*c]
    def jac(x):
        b,c,d,t=x
        p=np.r_[1.,x[:3]]
        return np.vstack([np.c_[-2*(H@p)[:,1:],np.ones(len(H))],[d,-2*c,b,0.]])
    opt=minimize(lambda x:x[3],z,jac=lambda x:[0.,0.,0.,1.],
                 constraints=[dict(type="ineq",fun=cs,jac=jac)],
                 bounds=[(0,1/3),(None,None),(0,None),(.8,None)],
                 method="SLSQP",options=dict(ftol=5e-14,maxiter=300))
    z=opt.x
    s=vals(z)
    h=int(np.argmax(s))
    if s[h]<=z[3]+1e-10 or h in active:
        break
    active.add(h)
print("minimax screen b,c,d,max ratio",z,"actual max",float(max(s)),"active count",len(active))
print("tight nonconstant constraints:")
for h in sorted(active,key=lambda h:-s[h])[:8]:
    obj=objects[h]
    print(obj[0],obj[1],hex(obj[2]),obj[3],"ratio",s[h])
print("exact rational candidates: b,c,d; number of screened violations; exact ratio at worst")
for b,c,d in ((Fraction(1,6),Fraction(0),Fraction(0)),
              (Fraction(1,6),Fraction(-1,6),Fraction(1,6)),
              (Fraction(1,6),Fraction(1,6),Fraction(1,6)),
              tuple(Fraction(float(t)).limit_denominator(10000) for t in z[:3])):
    sol=[float(b),float(c),float(d)]
    vv=vals(sol)
    h=int(np.argmax(vv))
    T,D=exact_poly(objects[h])
    p=np.asarray([1,b,c,d],dtype=object)
    rat=Fraction(9*(p@T@p),D)
    print(str((b,c,d)),int(sum(vv>1+1e-11)),str(rat),float(rat),objects[h])
```
