```python
import itertools as I, math, tempfile
from functools import cache
from collections import Counter
import networkx as nx, numpy as np, sympy as sp

m=np.arange(2,9,dtype='i8')
atlas=nx.graph_atlas_g()
E={}; ID={}; rep={}; P=[{},{}]; R={(0,0):np.ones((1,1,7),'i8')}
def dim(d): return 1<<max(0,d-1)

@cache
def tensor(a,b):
    C=np.zeros((dim(a+b),dim(a),dim(b)),'i8')
    def visit(s,i,j,u,v,w):
        C[w,u,v]+=1
        for h in range(s+1,a+b):
            for x in range(max(i,h-b),min(a,h-j)+1):
                y=h-x
                visit(h,x,y,u|(1<<(x-1) if 0<x<a else 0),
                      v|(1<<(y-1) if 0<y<b else 0),w|(1<<(h-1)))
    visit(0,0,0,0,0,0)
    return C

W=np.zeros((4,64),'i8')
for mask in range(64):
    h=np.array([1],dtype='i8'); old=0
    for i in range(1,8):
        if i==7 or mask>>(i-1)&1:
            d=i-old
            h=np.convolve(h,np.full(d+(i<7),(-1)**(d+1),'i8'))
            old=i
    for k in range(4):
        W[k,mask]=h[k]
        for j in range(7-2*k):
            h[j+k]-=W[k,mask]*math.comb(6-2*k,j)
    assert not h.any()

@cache
def prod(mode,a,g,b,h):
    return [np.einsum('qij,iv,jv->qv',tensor(a-1,b-k),P[mode][a,g][1],v)
            for k,v in enumerate(P[mode][b,h]) if k]
def blocks(mode,n,spl):
    A=[None]+[np.zeros((dim(n-k),7 if mode else 1),'i8') for k in range(1,n+1)]
    for key,c in spl.items():
        for k,v in enumerate(prod(mode,*key),2): A[k]+=c*v
    return A

@cache
def zero(a,g,b,h):
    n=a+b
    ans=np.zeros((1<<a,4 if n==7 else dim(n),7),'i8')
    for k in range(1,b+1):
        d=n-k
        if d==0: continue
        sl=slice(1<<(d-1),1<<d)
        C=tensor(a,b-k)
        if n==7: C=np.einsum('uq,qij->uij',W[:,sl],C)
        M=np.einsum('qij,jv->qiv',C,P[1][b,h][k])
        val=np.einsum('piv,qiv->pqv',R[a,g],M)
        if n==7: ans+=val
        else: ans[:,sl]+=val
    return ans

@cache
def project(n,V):
    w=np.arange(1<<n)
    return sum((((w>>v)&1)<<i for i,v in enumerate(V)),np.zeros_like(w))

lift=np.ones((8,7),'i8')
for k in range(2,8): lift[k]=lift[k-1]*(m-k+1)
keys=[]; vals=[]
for n in range(1,8):
    gs=[g for g in atlas if len(g)==n]; L=(1<<n)-1
    ed=E[n]=list(I.combinations(range(n),2))
    pos={e:i for i,e in enumerate(ed)}
    p=np.array(list(I.permutations(range(n))),'i2')
    tab=np.zeros((n,n),'i4')
    for i,(u,v) in enumerate(ed): tab[u,v]=tab[v,u]=1<<i
    imgs=[tab[p[:,u],p[:,v]] for u,v in ed]
    labels=ID[n]=np.full(1<<len(ed),-1,'i2'); code=[]; aut=[]
    if n<7: wit=np.zeros_like(labels)
    for gi,g in enumerate(gs):
        e=sum(int(tab[u,v]) for u,v in g.edges); code.append(e)
        orb=sum((c for i,c in enumerate(imgs) if e>>i&1),np.zeros(len(p),'i4'))
        labels[orb]=gi
        if n<7: wit[orb]=np.arange(len(p))
        else: aut.append(p[orb==e])
    assert labels.min()>=0
    if n<7: rep[n]=p[wit]
    vv=[tuple(i for i in range(n) if S>>i&1) for S in range(L+1)]
    bb=[[pos[e] for e in I.combinations(V,2)] for V in vv]
    parts=[()]
    for v in range(n):
        parts=[q for ps in parts for q in [ps+(1<<v,)]+
               [ps[:i]+(s|(1<<v),)+ps[i+1:] for i,s in enumerate(ps)]]
    eq=[np.array([sum(1<<j for s in ps for j in bb[s]) for ps in parts if len(ps)==k],
                 'i4') for k in range(1,n+1)]
    details=[]
    for gi,e in enumerate(code):
        rr=[(0,())]
        for V,bits in zip(vv[1:-1],bb[1:-1]):
            a=len(V); loc=sum(((e>>j)&1)<<i for i,j in enumerate(bits))
            rr.append((int(ID[a][loc]),tuple(V[i] for i in rep[a][loc])))
        rr.append((gi,vv[-1]))
        spl=Counter((S.bit_count(),rr[S][0],n-S.bit_count(),rr[L^S][0])
                    for S in range(1,L,2))
        details.append((rr,spl))
        A=blocks(0,n,spl)
        if nx.is_connected(gs[gi]):
            A[1][0]=1
            for k in range(2,n): A[1][1<<(n-k-1):1<<(n-k)]=A[k]
        P[0][n,gi]=A
    graphic=np.stack([P[0][n,i][1][:,0] for i in range(len(gs))])
    for gi,(rr,spl) in enumerate(details):
        e=code[gi]; A=blocks(1,n,spl)
        A[1]=np.stack([graphic[labels[e|s]].sum(0) for s in eq]).T@lift[1:n+1]
        P[1][n,gi]=A
        F=np.zeros((1<<n,4 if n==7 else dim(n),7),'i8')
        if n==7: F+=W[:,0,None]
        else: F[:,0]=1
        for S,(g,V) in enumerate(rr[:-1]):
            F+=zero(len(V),g,n-len(V),rr[L^S][0])[project(n,V)]
        if e==0: F[0]=0
        if n<7: R[n,gi]=F
        else:
            w=np.arange(128,dtype='i2')[:,None]; pp=aut[gi]
            images=sum(((w>>i)&1)<<pp[:,i] for i in range(7))
            take=np.flatnonzero((images.min(1)==w[:,0]) & ((e!=0)|(w[:,0]!=0)))
            keys.extend((e,int(j)) for j in take); vals.append(F[take])
    print("finished",n,len(gs),flush=True)

Y=np.concatenate(vals); del vals
T=np.array((720*sp.Matrix([[i**j for j in range(7)] for i in range(7)]).inv()).T,'i8')
assert int(abs(Y).max())*int(abs(T).sum(0).max())<2**63
G=Y@T
assert not (G%720).any()
G//=720
i=next(i for i,(e,w) in enumerate(keys) if e.bit_count()==1 and w==0)
assert G[i,:,:2].tolist()==[[720,720],[27640,23906],[92145,72338],[21420,15600]]
assert not G[i,:,2:].any()
bits=(108*(7*int(abs(G).max()))**4+1).bit_length(); base=1<<bits
def pack(p):
    v=0
    for a in p[::-1]: v=(v<<bits)+a
    return v
def unpack(v):
    ds=[]
    while v:
        a=v%(1<<bits)
        if a>=base//2: a-=base
        ds.append(a); v=(v-a)>>bits
    return ds or [0]
for marked in (False,True):
    cnt=Counter(); best=None; mins=None; bad=[]
    for i,(e,w) in enumerate(keys):
        if bool(w)!=marked: continue
        g=G[i].tolist(); a,b,c,d=map(pack,g)
        D=unpack(c*c*(b*b-4*c*a)+d*(18*c*b*a-4*b**3-27*d*a*a))
        assert len(D)<=25
        cnt["orbits"]+=1
        if min(D)>=0 and D[0]>0: cnt["Delta positive"]+=1
        else: bad.append((e,w,D))
        if min(g[3])>=0 and g[3][0]>0: cnt["no degree drop"]+=1
        if min(map(min,g))>=0 and min(p[0] for p in g)>0: cnt["positive coefficients"]+=1
        sep=[(a,-1000*a+100*b-10*c+d,a-b+c-d,d) for a,b,c,d in zip(*g)]
        if min(sep[0])>0 and all(min(row)>=0 for row in sep): cnt["separators"]+=1
        mins=sep[0] if mins is None else tuple(map(min,mins,sep[0]))
        if best is None or D[0]<best[0]: best=(D[0],e,w,Y[i,:,0].tolist())
    print("marked",marked,dict(cnt),"min Delta at 2",best,"separator minima at 2",mins,
          "first unresolved discriminant",bad[:1],flush=True)
```

