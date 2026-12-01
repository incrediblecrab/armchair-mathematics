```python
from itertools import permutations, product, groupby
from functools import cache
from collections import Counter, defaultdict
from math import comb, factorial
from time import monotonic
from ctypes.util import find_library
from shutil import which
import importlib.util
print("arithmetic",find_library("gmp"),which("c++"),bool(importlib.util.find_spec("flint")),flush=True)

@cache
def parts(n):
    if not n: return [()]
    return [s+(k,) for s in parts(n-1) for k in range(max(s,default=-1)+2)]
@cache
def canon(n,A,B,E):
    return min((n,sum(1<<p[i] for i in range(n) if A>>i&1),
                sum(1<<p[i] for i in range(n) if B>>i&1),
                tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E)))
               for p in permutations(range(n)))
start=canon(4,3,12,((0,2),(0,3),(1,2),(1,3)))
def subs(m): return [s for s in range(m+1) if s&m==s]
@cache
def kernel(core):
    n,A,B,E=core
    out=Counter()
    for f in parts(n):
        m=max(f)+1
        g=[sum(1<<i for i in range(n) if f[i]==k) for k in range(m)]
        N=(A,B,(1<<n)-1)
        M=tuple(sum(1<<k for k in range(m) if g[k]&v) for v in N)
        for flags in product(*(subs(v) for v in M)):
            adj=[1<<i for i in range(n)]
            for i,j in E: adj[i]|=1<<j; adj[j]|=1<<i
            for s,v in zip(flags,N):
                for i in range(n):
                    if v>>i&1 and s>>f[i]&1: adj[i]|=v&g[f[i]]
            valid=True
            for group in g:
                h=group&-group
                while True:
                    z=h
                    for i in range(n):
                        if h>>i&1: z|=adj[i]&group
                    if h==z: break
                    h=z
                if h!=group: valid=False;break
            if not valid: continue
            Q={tuple(sorted((f[i],f[j]))) for i,j in E if f[i]!=f[j]}
            for s,v in zip(flags,M):
                Q.update(tuple(sorted((i,j))) for i in range(m) if s>>i&1
                         for j in range(m) if i!=j and v>>j&1)
            q=canon(m,*M[:2],tuple(sorted(Q)))
            p,b,c=[s.bit_count() for s in flags]
            # Inclusion-exclusion replaces required nonempty slots by unrestricted slots.
            for u,v,w in product(range(p+1),range(b+1),range(c+1)):
                out[q,u,v,w]+=(-1)**(p+b+c-u-v-w)*comb(p,u)*comb(b,v)*comb(c,w)
    return {k:x for k,x in out.items() if x}
cores={start};todo=[start]
while todo:
    for q,*_ in kernel(todo.pop()):
        if q not in cores: cores.add(q);todo.append(q)
cores=sorted(cores,key=lambda q:(q[0],-len(q[-1]),q))
edges=defaultdict(lambda:defaultdict(dict))
for parent in cores:
    for (q,u,v,w),mult in kernel(parent).items():
        edges[q][w,v,u][parent]=mult
        assert parent==q or cores.index(q)<cores.index(parent)
print("compressed kernels:",len(cores),sum(map(lambda q:len(kernel(q)),cores)),
      "distinct transforms:",sum(len(edges[q]) for q in cores),flush=True)

W=96; base=1<<(8*W)
@cache
def bias(n): return (base//2)*((base**n-1)//(base-1))
def unpack(t,n):
    b=(t+bias(n)).to_bytes(n*W,'little')
    return [int.from_bytes(b[i:i+W],'little')-base//2 for i in range(0,n*W,W)]
def makeh(T,r):
    if not r: return 1
    v=unpack(T,r+1)
    d=0; half=[]
    for i in range((r+1)//2):
        d+=v[r-i]-v[i]
        h=-d if r&1 else d
        assert h>0
        half.append(h.to_bytes(W,'little'))
    return (-1)**r*int.from_bytes(b''.join(half+half[:r//2][::-1]),'little')

@cache
def wc(n,k,w):
    if n==0: return int(k==0)
    if k<0 or k>n: return 0
    return wc(n-1,k-1,w)+(k+w)*wc(n-1,k,w)
def cert(h):
    g=[]
    for v in h[:-1]: g.append(v-(g[-1] if g else 0))
    assert g==g[::-1] and g[-1]==h[-1] and len(g)==73
    def sign(p,k):
        s=g[-1]
        for j,v in enumerate(reversed(g[:-1]),1):
            s=-p*s+(v<<(k*j))
        return (s>0)-(s<0)
    prev=sign(1,0); assert prev
    num=0; sep=None
    for t in range(110):
        for p in range(32,16,-1):
            s=sign(p,5+t)
            if s:
                num+=s!=prev;prev=s
            if t==2 and p==32: sep=num
        if num==36: return num,sep
    return num,sep

def run(targets):
    t0=monotonic()
    coords=sorted({s for a,b,c in targets for s in product(range(a+1),range(b+1),range(c+1))})
    L=len(coords); idx={s:i for i,s in enumerate(coords)}
    @cache
    def lines(axis,w):
        data=[]
        for s in coords:
            n=s[axis]
            z=[]
            for j in range(n):
                wt=wc(n,j,w) if axis==2 else comb(n,j)*w**(n-j)
                if wt: z.append((idx[s[:axis]+(j,)+s[axis+1:]],wt))
            data.append(z)
        return data
    def dot(z,h):
        return sum(h[j]*v for j,v in z)
    def transform(h,axis,w):
        if axis!=2 and not w: return h
        return [v+dot(z,h) for v,z in zip(h,lines(axis,w))]
    incoming={q:[0]*L for q in cores}
    for q in cores:
        selfops=[(w,v,u) for (w,v,u),dest in edges[q].items() if q in dest]
        assert len(selfops)==1 and edges[q][selfops[0]][q]==1
        w,v,u=selfops[0]
        C,B,A=lines(2,w),lines(1,v),lines(0,u)
        h=[]; hc=[]; hcb=[]
        row=incoming.pop(q)
        for i,s in enumerate(coords):
            c0=dot(C[i],h); b0=dot(B[i],hc); a0=dot(A[i],hcb)
            val=makeh(row[i]+c0+b0+a0,q[0]+sum(s)-1)
            h.append(val);hc.append(val+c0);hcb.append(val+c0+b0)
        del row,hc,hcb
        keys=sorted(k for k,de in edges[q].items() if any(p!=q for p in de))
        for w,ks in groupby(keys,lambda k:k[0]):
            h1=transform(h,2,w)
            for v,ls in groupby(ks,lambda k:k[1]):
                h2=transform(h1,1,v)
                for k in ls:
                    h3=transform(h2,0,k[2])
                    for p,mul in edges[q][k].items():
                        if p!=q:
                            row=incoming[p]
                            for i,x in enumerate(h3): row[i]+=mul*x
        if q==start: break
    hist=Counter();fail=[]
    for a,b,c in targets:
        r=3+a+b+c
        pol=unpack((-1)**r*h[idx[a,b,c]],r)
        assert pol==pol[::-1] and pol[0]==factorial(c+1)-factorial(c+2)*(2**a+2**b)+factorial(c+3)*2**(a+b)
        count,side=cert(pol);hist[count,side]+=1
        if count!=36:
            fail.append((a,b,c));print("unresolved",a,b,c,"coeff",pol,flush=True)
    lines.cache_clear()
    print("sample",targets[0],targets[-1],"N",len(targets),"states/core",L,
          "histogram (certified pairs, roots between -1 and -1/4)",dict(hist),
          "unresolved",fail,"seconds",round(monotonic()-t0,1),flush=True)
run([(a,70-a,1) for a in range(1,36)])
run([(1,b,70-b) for b in range(1,69)])
```
