```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import prod
import numpy as np
from sympy import isprime, primitive_root

def hooks(a,k):
    return [k*(v-j)+1+sum(b>=j for b in a[i+1:])
            for i,v in enumerate(a) for j in range(1,v+1)]

def setup(f,u):
    if f==1:
        m=3*u
        return 3,(m,)*3+(m-1,)*4+(m-2,), (m,2,1,1,1,1), [(u+2,)*3],21*u-12
    if f==2:
        a=(2*u-1,2*u-2,u+1,u,2)
        return 2,a,a,[(2*u,)*3],0
    a=(4+u,4+u,3,3,2,2,1,1)
    return 3,a,a,[((sum(a)-c+1)//2,(sum(a)-c)//2,c) for c in (2,3,4)],0

def factor_key(C):
    return tuple((h if e>0 else -h) for h,e in sorted(C.items()) for _ in range(abs(e)))

def graph(k,rho,vs):
    layers=[[] for _ in range(3*k+1)]
    ids={}
    def kernel(d,C):
        key=d,factor_key(C)
        return ids.setdefault(key,len(ids))
    @cache
    def children(a):
        return [(tuple(x for x in b if x),sum(a)-sum(b))
                for b in product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,))))]
    @cache
    def cell(a,i,j):
        l=sum(b>=j for b in a[i+1:])
        return k*(a[i]-j)+l+1,k*(a[i]-j+1)+l
    @cache
    def psi(a,b):
        bb=b+(0,)*(len(a)-len(b))
        R=[i for i in range(len(a)) if a[i]>bb[i]]
        S={j for i in R for j in range(bb[i]+1,a[i]+1)}
        C=Counter()
        for i in R:
            for j in range(1,bb[i]+1):
                if j not in S:
                    x,y=cell(b,i,j); z,w=cell(a,i,j)
                    C[x]+=1; C[y]-=1; C[z]-=1; C[w]+=1
        return C
    @cache
    def node(j,a,w):
        if len(a)>j or min(w)<0: return -1
        for t in range(1,len(w)):
            if sum(w[:t])>sum(a[:k*t]) or sum(w[t:])>sum(a[:j-k*t]): return -1
        if j==k:
            assert w==(sum(a),)
            C=Counter(k+k*h-i for i,v in enumerate(a) for h in range(v))
            C.subtract(hooks(a,k))
            entry=kernel(sum(i*v for i,v in enumerate(a)),C)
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
    terms=[]
    for v in vs:
        group=[]
        for p in permutations((2,1,0)):
            w=tuple(sorted((b+d-e for b,d,e in zip(v,(2,1,0),p)),reverse=True))
            s=(-1)**sum(p[i]<p[j] for i in range(3) for j in range(i+1,3))
            group.append((s,node(3*k,rho,w)))
        terms.append(group)
    leaves=np.array(layers[k],dtype=np.intp)
    steps=[]
    for layer in layers[k+1:]:
        starts=np.cumsum([0]+[len(z) for z in layer],dtype=np.intp)
        edges=np.array([e for z in layer for e in z],dtype=np.intp).reshape(-1,2)
        steps.append((starts,edges[:,0],edges[:,1]))
    keys=list(ids)
    sh=np.array([d for d,_ in keys],dtype=np.intp)
    cols=[]
    for t in range(max((len(c) for _,c in keys),default=0)):
        cols.append(np.array([(i,c[t]) for i,(_,c) in enumerate(keys) if len(c)>t],dtype=np.intp).T)
    for fun in (children,cell,psi,node): fun.cache_clear()
    return terms,leaves,steps,sh,cols

def modpow(a,n,p):
    y=np.ones_like(a)
    while n:
        if n&1: y=y*a%p
        n//=2
        if n: a=a*a%p
    return y

def oneprime(p,g,k,rho,D,L,G):
    _,leaves,steps,sh,cols=G
    hook=hooks(rho,k)
    mx=max([1,max(sh),max(hook)]+[int(np.max(np.abs(c))) for _,c in cols])
    root=pow(g,(p-1)//L,p)
    xs=np.array([g*pow(root,j,p)%p for j in range(L)],dtype=np.int64)
    qp=np.ones((mx+1,L),dtype=np.int64)
    for i in range(1,mx+1): qp[i]=qp[i-1]*xs%p
    fs=np.ones((2*mx+1,L),dtype=np.int64)
    fs[1:mx+1]=(1-qp[1:])%p
    assert np.all(fs[1:mx+1])
    fs[mx+1:]=modpow(fs[1:mx+1][::-1],p-2,p)
    raw=np.ones(L,dtype=np.int64)
    for h in hook: raw=raw*fs[h]%p
    width=min(L,max(8,1200000//max([1,len(sh)]+[len(ch) for _,ch,_ in steps])))
    dest=np.zeros((len(steps[-1][0])-1,L),dtype=np.int64)
    for l in range(0,L,width):
        sl=slice(l,min(L,l+width))
        ks=qp[sh,sl].copy()
        for ids,c in cols: ks[ids]=ks[ids]*fs[c,sl]%p
        vals=ks[leaves]
        for starts,ch,wt in steps:
            tmp=vals[ch]*ks[wt]
            if int(np.diff(starts).max())*(p-1)**2>=2**63: tmp%=p
            vals=np.add.reduceat(tmp,starts[:-1],axis=0)%p
        dest[:,sl]=vals*raw[sl]%p
    rev=[int(format(i,'0%db'%(L.bit_length()-1))[::-1],2) for i in range(L)]
    a=dest[:,rev].copy()
    h=1
    while h<L:
        blocks=a.reshape(len(a),-1,2*h)
        tw=np.array([pow(root,-j*(L//(2*h)),p) for j in range(h)],dtype=np.int64)
        x=blocks[:,:,:h].copy(); y=blocks[:,:,h:]*tw%p
        blocks[:,:,:h]=(x+y)%p; blocks[:,:,h:]=(x-y)%p
        h*=2
    mul=np.array([pow(L,-1,p)*pow(g,-i,p)%p for i in range(L)],dtype=np.int64)
    a=a*mul%p
    assert not np.any(a[:,D+1:])
    return a[:,:D+1].tolist()

def restore(x,k,orig,rho,shift):
    while x and x[-1]==0: x.pop()
    if not x: return []
    C=Counter(hooks(orig,k)); C.subtract(hooks(rho,k)); C[1]-=sum(orig)
    for h,e in C.items():
        for _ in range(max(0,e)):
            z=x+[0]*h
            for i,b in enumerate(x): z[i+h]-=b
            x=z
    for h,e in C.items():
        for _ in range(max(0,-e)):
            for i in range(h,len(x)): x[i]+=x[i-h]
            assert len(x)>h and not any(x[-h:])
            x=x[:-h]
    return [0]*shift+x

def solve(f,u):
    k,orig,rho,vs,shift=setup(f,u)
    G=graph(k,rho,vs)
    D=sum(hooks(rho,k))+(k-1)*sum(rho)
    L=1<<D.bit_length()
    M=1; arr=None; j=100000000//L
    while M<=2*(6*k)**sum(rho):
        j+=1; p=j*L+1
        if not isprime(p): continue
        a=oneprime(p,int(primitive_root(p)),k,rho,D,L,G)
        if arr is None: arr=a
        else:
            inv=pow(M,-1,p)
            for row,ar in zip(arr,a):
                for i,v in enumerate(ar): row[i]+=M*((v-row[i])*inv%p)
        M*=p
    H=sum(hooks(orig,k))+(k-2)*sum(orig)
    polys=[]
    for row in arr:
        x=restore([v if 2*v<M else v-M for v in row],k,orig,rho,shift)
        assert len(x)<=H+1
        x.extend([0]*(H+1-len(x)))
        assert x==x[::-1]
        polys.append(x)
    zero=[0]*(H+1)
    for v,group in zip(vs,G[0]):
        seq=[([s*b for b in polys[ix]] if ix>=0 else zero) for s,ix in group]
        cnt=sum(any(x) for x in seq)
        if f==3: assert cnt==2*(v[2]-1)
        z=list(map(sum,zip(*seq)))
        supp=[i for i,b in enumerate(z) if b]
        neg=[(i,b) for i,b in enumerate(z) if b<0]
        d=supp[0] if supp else H//2
        print("f,u,v",f,u,v,"H",H,"terms",cnt,"range",
              (supp[0],supp[-1]) if supp else None,"positive",sum(b>0 for b in z),
              "negative",len(neg),neg[:1],"first3",z[d:d+3],"middle",z[H//2],
              "split@"+str(d),[s[d] for s in seq],flush=True)

for f,us in ((1,range(2,7)),(2,range(4,7)),(3,range(5))):
    for u in us: solve(f,u)
```
