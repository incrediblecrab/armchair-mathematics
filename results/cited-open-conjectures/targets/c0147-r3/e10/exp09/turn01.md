```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="three_weyl_"))
src = r'''
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import prod
from time import monotonic
import numpy as np
from sympy import isprime, primitive_root

def hooks(shape,k):
    return [k*(a-j)+sum(b>=j for b in shape[i+1:])+1
            for i,a in enumerate(shape) for j in range(1,a+1)]

def encode(cnt):
    return tuple((h if e>0 else -h) for h,e in sorted(cnt.items()) for _ in range(abs(e)))

def targets(f,u):
    if f==1:
        m=3*u
        return 3,(m,)*3+(m-1,)*4+(m-2,), (m,2,1,1,1,1), [(u+2,)*3],21*u-12
    if f==2:
        a=(2*u-1,2*u-2,u+1,u,2)
        return 2,a,a,[(2*u,)*3],0
    a=(4+u,4+u,3,3,2,2,1,1)
    n=sum(a)
    return 3,a,a,[((n-c+1)//2,(n-c)//2,c) for c in (2,3,4)],0

class Graph:
    def __init__(self,f,u):
        k,orig,rho,vs,shift=targets(f,u)
        self.k,self.orig,self.rho,self.vs,self.shift=k,orig,rho,vs,shift
        layers=[[] for _ in range(3*k+1)]
        kid={}
        def kernel(sh,fac):
            key=(sh,fac)
            if key not in kid: kid[key]=len(kid)
            return kid[key]
        @lru_cache(None)
        def children(a):
            return [(tuple(v for v in b if v),sum(a)-sum(b))
                    for b in product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,))))]
        @lru_cache(None)
        def bd(a):
            return {(i,j):(k*(x-j)+sum(z>=j for z in a[i+1:])+1,
                           k*(x-j+1)+sum(z>=j for z in a[i+1:]))
                    for i,x in enumerate(a) for j in range(1,x+1)}
        @lru_cache(None)
        def psi(a,b):
            bb=b+(0,)*(len(a)-len(b))
            rows=[i for i in range(len(a)) if a[i]>bb[i]]
            cols={j for i in rows for j in range(bb[i]+1,a[i]+1)}
            v=Counter()
            for i in rows:
                for j in range(1,bb[i]+1):
                    if j not in cols:
                        x,y=bd(b)[i,j]; z,w=bd(a)[i,j]
                        v[x]+=1; v[y]-=1; v[z]-=1; v[w]+=1
            return encode(v)
        @lru_cache(None)
        def node(j,a,w):
            if len(a)>j or min(w)<0: return -1
            for t in range(1,len(w)):
                if sum(w[:t])>sum(a[:k*t]) or sum(w[t:])>sum(a[:j-k*t]):
                    return -1
            if j==k:
                den=Counter(hooks(a,k))
                num=Counter(k+k*h-i for i,row in enumerate(a) for h in range(row))
                num.subtract(den)
                entry=kernel(sum(i*row for i,row in enumerate(a)),encode(num))
            else:
                h=(j-1)%k
                entry=[]
                for b,d in children(a):
                    if d>w[-1] or (h==0 and d!=w[-1]): continue
                    rem=w[:-1]+((w[-1]-d,) if h else ())
                    ix=node(j-1,b,rem)
                    if ix>=0: entry.append((ix,kernel(h*d,psi(a,b))))
                if not entry: return -1
            ix=len(layers[j]); layers[j].append(entry)
            return ix
        self.signterms=[]
        for v in vs:
            terms=[]
            for p in permutations((2,1,0)):
                w=tuple(sorted((b+d-e for b,d,e in zip(v,(2,1,0),p)),reverse=True))
                sg=(-1)**sum(p[i]<p[j] for i in range(3) for j in range(i+1,3))
                terms.append((sg,node(3*k,rho,w)))
            self.signterms.append(terms)
        self.leaves=np.array(layers[k],dtype=np.intp)
        self.steps=[]
        for layer in layers[k+1:]:
            starts=np.cumsum([0]+[len(z) for z in layer],dtype=np.intp)
            edges=np.array([e for z in layer for e in z],dtype=np.intp).reshape(-1,2)
            self.steps.append((starts,edges[:,0],edges[:,1]))
        keys=list(kid)
        self.sh=np.array([sh for sh,fac in keys],dtype=np.intp)
        self.fcols=[]
        for j in range(max((len(t) for sh,t in keys),default=0)):
            pairs=[(i,t[j]) for i,(sh,t) in enumerate(keys) if len(t)>j]
            self.fcols.append(np.array(pairs,dtype=np.intp).T)
        self.mx=max([1]+list(self.sh)+hooks(rho,k)+[abs(z) for _,fa in keys for z in fa])
        self.degree=sum(hooks(rho,k))+(k-1)*sum(rho)
        self.L=1<<self.degree.bit_length()
        self.bound=(6*k)**sum(rho)
        for func in (children,bd,psi,node): func.cache_clear()
    def info(self):
        return (self.degree,self.L,len(self.sh),[len(t[1]) for t in self.steps],
                [sum(ix>=0 for _,ix in terms) for terms in self.signterms])

def modpow(a,n,p):
    y=np.ones_like(a)
    while n:
        if n&1: y=y*a%p
        n//=2
        if n: a=a*a%p
    return y

def oneprime(G,p,g):
    L=G.L
    root=pow(g,(p-1)//L,p)
    xs=np.array([g*pow(root,j,p)%p for j in range(L)],dtype=np.int64)
    qp=np.ones((G.mx+1,L),dtype=np.int64)
    for h in range(1,len(qp)): qp[h]=qp[h-1]*xs%p
    fs=np.ones((2*G.mx+1,L),dtype=np.int64)
    fs[1:G.mx+1]=(1-qp[1:])%p
    assert np.all(fs[1:G.mx+1])
    fs[G.mx+1:]=modpow(fs[1:G.mx+1][::-1],p-2,p)
    raw=np.ones(L,dtype=np.int64)
    for h in hooks(G.rho,G.k): raw=raw*fs[h]%p
    emax=max((len(v) for _,v,_ in G.steps),default=1)
    width=min(L,max(8,1400000//max(1,emax,len(G.sh))))
    dest=np.zeros((len(G.steps[-1][0])-1,L),dtype=np.int64)
    for l in range(0,L,width):
        sl=slice(l,min(L,l+width))
        ks=qp[G.sh,sl].copy()
        for ids,fc in G.fcols:
            ks[ids]=ks[ids]*fs[fc,sl]%p
        vals=ks[G.leaves]
        for starts,child,weight in G.steps:
            if len(child)==0:
                vals=np.zeros((0,ks.shape[1]),dtype=np.int64)
                continue
            terms=vals[child]*ks[weight]
            if int(np.diff(starts).max())*(p-1)**2>=2**63: terms%=p
            vals=np.add.reduceat(terms,starts[:-1],axis=0)%p
        dest[:,sl]=vals*raw[sl]%p
    rev=[int(format(i,'0%db'%(L.bit_length()-1))[::-1],2) for i in range(L)]
    a=dest[:,rev].copy()
    h=1
    while h<L:
        a3=a.reshape(len(a),-1,2*h)
        tw=np.array([pow(root,(-j*(L//(2*h)))%(p-1),p) for j in range(h)],dtype=np.int64)
        x=a3[:,:,:h].copy(); y=a3[:,:,h:]*tw%p
        a3[:,:,:h]=(x+y)%p; a3[:,:,h:]=(x-y)%p
        h*=2
    mul=np.array([pow(L,-1,p)*pow(g,-i,p)%p for i in range(L)],dtype=np.int64)
    a=a*mul%p
    assert not np.any(a[:,G.degree+1:])
    return a[:,:G.degree+1]

def trim(x):
    while x and x[-1]==0: x.pop()
    return x

def restore(G,x):
    x=trim(x[:])
    if not x:return []
    factors=Counter(hooks(G.orig,G.k))
    factors.subtract(hooks(G.rho,G.k))
    factors[1]-=sum(G.orig)
    for h,e in factors.items():
        for _ in range(max(0,e)):
            z=x+[0]*h
            for i,a in enumerate(x):z[i+h]-=a
            x=z
    for h,e in factors.items():
        for _ in range(max(0,-e)):
            for i in range(h,len(x)): x[i]+=x[i-h]
            assert len(x)>h and not any(x[-h:]), ('remainder',h)
            x=x[:-h]
    return [0]*G.shift+x

def solve(f,u,verbose=True):
    t0=monotonic()
    G=Graph(f,u)
    if verbose: print("graph",f,u,G.info(),flush=True)
    M=1; arr=None
    j=100000000//G.L
    while M<=2*G.bound:
        j+=1
        p=j*G.L+1
        if not isprime(p): continue
        a=oneprime(G,p,int(primitive_root(p))).tolist()
        if arr is None: arr=a
        else:
            inv=pow(M,-1,p)
            for row,ar in zip(arr,a):
                for i,v in enumerate(ar):row[i]+=M*((v-row[i])*inv%p)
        M*=p
    polys=[restore(G,[v if 2*v<M else v-M for v in row]) for row in arr]
    H=sum(hooks(G.orig,G.k))+(G.k-2)*sum(G.orig)
    for v,terms in zip(G.vs,G.signterms):
        seq=[[sg*b for b in polys[ix]] if ix>=0 else [] for sg,ix in terms]
        z=[sum(s[d] for s in seq if d<len(s)) for d in range(H+1)]
        assert all(len(s)<=H+1 for s in seq) and z==z[::-1]
        supp=[i for i,b in enumerate(z) if b]
        neg=[(i,b) for i,b in enumerate(z) if b<0]
        d=supp[0] if supp else 0
        print("result",f,u,v,"H",H,"support",(d,supp[-1]) if supp else None,
              "npos",sum(b>0 for b in z),"neg",neg[:3],"edges",z[d:d+3],
              "middle",z[H//2],"signed_at_onset",[s[d] if d<len(s) else 0 for s in seq],
              "sec",round(monotonic()-t0,2),flush=True)
'''
(work/"weyl.py").write_text(src)
print("workspace",str(work),flush=True)
exec(compile(src,str(work/"weyl.py"),"exec"))
solve(1,2)
for f,us in [(1,range(3,7)),(2,range(4,7)),(3,range(5))]:
    for u in us:
        gg=Graph(f,u)
        print("schedule",f,u,gg.info(),flush=True)
```
