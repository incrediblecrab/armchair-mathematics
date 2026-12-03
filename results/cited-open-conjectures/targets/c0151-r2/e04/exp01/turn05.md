```python
import itertools, math
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import minimize

# Test whether *any* shared Gram survives, not just the two choices already tried.
# Reversal can be symmetrized. On balanced K_{s,s,s}, equality forces each
# local Gram to kill the sum of its three nonempty pattern indicators.
# In the (u,v,o) basis of turn 3 this leaves coefficients a,b,c,d, a+3b=1.
# For part sizes (s,s,t), the derivative of the squared norm with respect
# to b at b=1/6 is proportional to 4s(s-t)^3. At b=1/6 the residual is
# exactly (2/3)J. Convexity, using both t<s and t>s, forces b=1/6.
# Thus 6G=3uu'+vv'+p(vo'+ov')+qoo', with q>=p^2.
rng = np.random.default_rng(411805)
objects, blocks = [], []

def edges(k):
    return list(itertools.combinations(range(k),2))

def encode(A):
    return sum(int(A[i,j])<<h for h,(i,j) in enumerate(edges(len(A))))

def decode(k,mask):
    A=np.zeros((k,k),dtype=np.int64)
    for h,(i,j) in enumerate(edges(k)):
        A[i,j]=A[j,i]=(mask>>h)&1
    return A

def features(A):
    i,j=np.triu(A,1).nonzero()
    z=2*A[i]+A[j]
    assert not np.any(((z==3).astype(int)@A)*(z==3))
    u,v,o=np.array([0,1,-1,0])[z],np.array([0,1,1,-2])[z],(z==0).astype(int)
    outer=lambda a,b:a[:,:,None]*b[:,None,:]
    return i,j,np.stack([3*outer(u,u)+outer(v,v),
                         outer(o,v)+outer(v,o),outer(o,o)],axis=1).reshape(len(i),-1)

def feed(A,W):
    k=len(A)
    if not A.any():
        return
    i,j,B=features(A)
    mask=encode(A)
    for start in range(0,len(W),80):
        w=W[start:start+80]
        ew=w[:,i]*w[:,j]
        n,m=w.sum(1),ew.sum(1)
        keep=18*m>4*n*n
        w,ew,n,m=w[keep],ew[keep],n[keep],m[keep]
        if not len(n):
            continue
        X=(ew@B).reshape(-1,3,k,k)
        X[:,0]+=6*m[:,None,None]*A
        # Ignore constant quadratics: they cannot constrain p or q.
        keep=np.any(X[:,1:]!=0,axis=(1,2,3))
        X,w,n,m=X[keep],w[keep],n[keep],m[keep]
        if not len(n):
            continue
        X=X*(np.sqrt(w[:,:,None]*w[:,None,:])/(4*n*m)[:,None,None])[:,None]
        X=X.reshape(-1,3,k*k)
        blocks.append(X@X.transpose(0,2,1))
        objects.extend((k,mask,tuple(map(int,wi))) for wi in w)

for G in nx.graph_atlas_g():
    k=len(G)
    if k<3 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    A=nx.to_numpy_array(G,dtype=int)
    W=np.vstack([np.ones((1,k),int),rng.integers(1,8,(50,k)),
                 np.rint(np.exp(rng.uniform(0,6,(100,k)))).astype(int),
                 1+(np.arange(k)==np.arange(k)[:,None])*np.array([3,8,20])[:,None,None]
                 .reshape(3,1,1)] if False else
                [np.ones((1,k),int),rng.integers(1,8,(50,k)),
                 np.rint(np.exp(rng.uniform(0,6,(100,k)))).astype(int),
                 (1+np.array([3,7,15])[:,None,None]*np.eye(k,dtype=int)).reshape(-1,k)])
    feed(A,W)

for t in range(2,9):
    # Independent hub joined to t disjoint complete bipartite components.
    k=1+2*t
    A=np.zeros((k,k),int)
    A[0,1:]=A[1:,0]=1
    for i in range(1,k,2):
        A[i,i+1]=A[i+1,i]=1
    W=rng.integers(1,18,(420,k))
    W[:,0]=np.maximum(1,np.rint(W[:,1:].sum(1)*rng.uniform(.24,2.4,len(W))).astype(int))
    U=np.ones((4*k,k),int)
    U[:,0]=np.arange(1,len(U)+1)
    feed(A,np.vstack([U,W]))

for s in (2,3,4,6):
    k=3*s
    g=np.arange(k)//s
    for rep in range(28):
        A=(g[:,None]!=g[None,:]).astype(int)
        a,b=np.triu(A,1).nonzero()
        if rep%3==0:
            drop=(a%s==b%s)
        elif rep%3==1:
            drop=rng.random(len(a))<rng.uniform(.02,.26)
        else:
            drop=(a%s==0)&(b%s==0)&(rng.random(len(a))<.8)
        A[a[drop],b[drop]]=A[b[drop],a[drop]]=0
        W=rng.integers(1,25,(100,k))+rng.integers(0,90,(100,3))[:,g]
        feed(A,W)

H=np.concatenate(blocks)
def values(x):
    v=np.r_[1.,x[:2]]
    return (H@v)@v
z=np.array([.8,.65,1.005])
active=set(np.argsort(values(z))[-12:].tolist())
for step in range(80):
    S=H[sorted(active)]
    def con(x):
        p,q,t=x
        v=np.array([1.,p,q])
        return np.r_[t-(S@v)@v,q-p*p]
    def jac(x):
        p,q,t=x
        return np.vstack([np.c_[-2*(S@np.array([1.,p,q]))[:,1:],np.ones(len(S))],[-2*p,1.,0.]])
    res=minimize(lambda x:x[2],z,jac=lambda x:[0.,0.,1.],method="SLSQP",
                 constraints=[dict(type="ineq",fun=con,jac=jac)],
                 options=dict(ftol=2e-14,maxiter=300))
    z=res.x
    R=values(z)
    h=int(np.argmax(R))
    if R[h]<=z[2]+2e-11 or h in active:
        break
    active.add(h)
print("nonconstant dense quadratics",len(H),"active",len(active),"minimax p,q,t",z,"actual max",float(max(R)))

def exact(obj):
    k,mask,ww=obj
    A=decode(k,mask)
    i,j,B=features(A)
    w=np.array(ww,dtype=object)
    ew=w[i]*w[j]
    m=sum(ew)
    X=(ew@B.astype(object)).reshape(3,k,k)
    X[0]+=6*m*A
    X=X.reshape(3,-1)
    T=(X*np.outer(w,w).ravel())@X.T
    T[0,0]-=16*(sum(w)*m)**2
    return T

# Each rational tangent to [1,p,q] T [1,p,q]' <= 0 is a necessary
# affine inequality. An exact positive combination giving 0*p+0*q+C<=0,
# C>0, would disprove existence of a universal shared Gram.
p0,q0=[F(float(x)).limit_denominator(10000) for x in z[:2]]
points=[(p0,q0),(p0+F(1,1000),q0),(p0-F(1,1000),q0),
        (p0,q0+F(1,1000)),(p0,q0-F(1,1000))]
ids=[]
for h in sorted(active,key=lambda h:-R[h]):
    if objects[h] not in ids:
        ids.append(objects[h])
ids=ids[:12]
cuts=[]
def cut(a,b,c,src):
    a,b,c=map(F,(a,b,c))
    D=math.lcm(a.denominator,b.denominator,c.denominator)
    t=[int(x*D) for x in (a,b,c)]
    g=math.gcd(*t) or 1
    cuts.append((*(v//g for v in t),src))

for idx,obj in enumerate(ids):
    T=exact(obj)
    for p,q in points:
        v=np.array([1,p,q],dtype=object)
        val=v@T@v
        a,b=2*(T@v)[1:]
        cut(a,b,val-a*p-b*q,(idx,p,q))
for p,q in points:
    cut(2*p,-1,-p*p,("PSD",p))
def find_contradiction():
    for a,b,c,src in cuts:
        if not a and not b and c>0:
            return [(1,(a,b,c,src))]
    for f,g in itertools.combinations(cuts,2):
        a,b,c,_=f
        d,e,k,_=g
        if a*e==b*d and a*d+b*e<0:
            x,y=(abs(d),abs(a)) if a else (abs(e),abs(b))
            if x*c+y*k>0:
                return [(x,f),(y,g)]
    for f,g,h in itertools.combinations(cuts,3):
        det=lambda t,u:t[0]*u[1]-t[1]*u[0]
        u,v,w=det(g,h),det(h,f),det(f,g)
        if max(u,v,w)<0:
            u,v,w=-u,-v,-w
        if min(u,v,w)>0 and u*f[2]+v*g[2]+w*h[2]>0:
            return list(zip((u,v,w),(f,g,h)))
proof=find_contradiction()
if proof:
    den=math.gcd(*(a for a,_ in proof))
    print("EXACT obstruction to universal shared Gram (not to edge-dependent Grams):")
    for a,(u,v,w,src) in proof:
        print("weight",a//den,"cut",u,v,w,"source",src)
        if isinstance(src[0],int):
            k,mask,weights=ids[src[0]]
            print("  object k,lex mask,weights",k,hex(mask),weights)
    print("summed constant",sum((a//den)*row[2] for a,row in proof))
else:
    for obj in ids[:5]:
        k,mask,w=obj
        print("active object",k,hex(mask),w,"exact excess polynomial matrix",exact(obj).tolist())
    print("rounded minimax point",p0,q0,"q-p^2",q0-p0*p0)
```
