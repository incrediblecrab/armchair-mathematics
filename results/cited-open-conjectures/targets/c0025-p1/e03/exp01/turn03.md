```python
from pathlib import Path
import sys
work = next(Path.cwd().glob("f4cosets-g5k3vrlm"))
src = r'''
from itertools import combinations
from math import prod
from collections import Counter
import numpy as np
from f4model import image, mul, lut, batch

def polymul(a,b):
    return sumxor(a<<i for i in range(b.bit_length()) if b>>i&1)
def sumxor(xs):
    a=0
    for b in xs: a^=b
    return a
def rem(a,b):
    while a.bit_length()>=b.bit_length(): a ^= b<<(a.bit_length()-b.bit_length())
    return a
def polys():
    ir=[]
    for f in range(3,512,2):
        if all(rem(f,h) for h in ir if 2*(h.bit_length()-1)<=f.bit_length()-1):
            ir.append(f)
    return ir
def blocklists():
    opts=[]
    for f in polys():
        p=1
        for k in range(1,9//(f.bit_length()-1)+1):
            p=polymul(p,f)
            opts.append((f,k,p,p.bit_length()-1))
    def go(i,n,bs):
        if n==0:
            yield bs
        else:
            for j in range(i,len(opts)):
                if opts[j][3]<=n:
                    yield from go(j,n-opts[j][3],bs+[opts[j]])
    for bs in go(0,8,[]):
        c=Counter((f,k) for f,k,p,d in bs)
        if all(c[int(bin(f)[2:][::-1],2),k]==v for (f,k),v in c.items()):
            yield bs
def linbase(xs):
    b={}
    for x in xs:
        while x and x.bit_length() in b: x ^= b[x.bit_length()]
        if x: b[x.bit_length()]=x
    return list(b.values())
def kernel(cols):
    b={}; ans=[]
    for j,x in enumerate(cols):
        w=1<<j
        while x and x.bit_length() in b:
            y,v=b[x.bit_length()]
            x^=y; w^=v
        if not x: ans.append(w)
        else: b[x.bit_length()]=(x,w)
    return ans
pairs=list(combinations(range(8),2))
Id=tuple(1<<j for j in range(8))
def pairing_matrix(v):
    rows=[0]*8
    for i,(r,s) in enumerate(pairs):
        if v>>i&1:
            rows[r]^=1<<s
            rows[s]^=1<<r
    return rows
def pull(form,M):
    rows=pairing_matrix(form)
    pat=[image(rows,m) for m in M]
    return sum(((pat[r]&M[s]).bit_count()%2)<<i for i,(r,s) in enumerate(pairs))
def sympbasis(form):
    rows=pairing_matrix(form)
    V=list(Id); A=[]
    while V:
        x=V.pop(0)
        if not any((image(rows,x)&y).bit_count()%2 for y in V): return
        y=next(y for y in V if (image(rows,x)&y).bit_count()%2)
        V.remove(y)
        rx,ry=image(rows,x),image(rows,y)
        V=[z ^ (x if (ry&z).bit_count()%2 else 0) ^ (y if (rx&z).bit_count()%2 else 0) for z in V]
        A.extend((x,y))
    return A
def invmap(M):
    d={image(M,x):x for x in range(256)}
    return tuple(d[v] for v in Id)
def classes(bs):
    A=[]; starts=[]
    for f,k,p,d in bs:
        s=len(A); starts.append(s)
        A.extend((1<<(s+i+1) if i+1<d else (p^(1<<d))<<s) for i in range(d))
    B=kernel([pull(1<<j,A)^(1<<j) for j in range(28)])
    if not B: return
    dim=sum((f.bit_length()-1)*min(k,l) for f,k,p,d in bs for g,l,_,_ in bs if f==g)
    C=1<<dim
    for (f,k),m in Counter((f,k) for f,k,_,_ in bs).items():
        for i in range(1,m+1):
            t=1<<(i*(f.bit_length()-1))
            C=(C//t)*(t-1)
    assert len(B)<=19, (bs,len(B))
    piv={}; 
    for j,x in enumerate(B):
        w=1<<j
        while x.bit_length() in piv:
            y,v=piv[x.bit_length()]; x^=y; w^=v
        piv[x.bit_length()]=(x,w)
    def coords(x):
        w=0
        while x:
            y,v=piv[x.bit_length()]; x^=y; w^=v
        return w
    gen=set()
    for i,(f,k,p,d) in enumerate(bs):
        for j,(g,l,h,e) in enumerate(bs):
            if f!=g: continue
            if i==j:
                images=[u for u in range(1,1<<d) if rem(u,f)]
            else:
                images=linbase(u for u in range(1,1<<d) if not rem(polymul(u,h),p))
            for u in images:
                L=list(Id); w=u<<starts[i]
                for t in range(e):
                    pos=starts[j]+t
                    L[pos]=(0 if i==j else L[pos])^w
                    w=image(A,w)
                V=tuple(coords(pull(b,L)) for b in B)
                if any(c!=(1<<r) for r,c in enumerate(V)): gen.add(V)
    X=np.arange(1<<len(B),dtype=np.uint32)
    perms=[batch(lut(M),X) for M in sorted(gen)]
    labels=X.copy()
    while True:
        old=labels.copy()
        for perm in perms:
            np.minimum(labels,labels[perm],out=labels)
        labels=labels[labels]
        if np.array_equal(old,labels): break
    reps, sizes=np.unique(labels,return_counts=True)
    for r,size in zip(reps,sizes):
        S=sympbasis(image(B,int(r)))
        if S is not None:
            size=int(size)
            assert C%size==0
            yield tuple(mul(invmap(S),mul(A,S))),C//size
def getclasses():
    from f4model import H8
    sp=47377612800
    t=next(M for M in H8 if len(linbase([c^u for c,u in zip(M,Id)]))==1)
    out=[(Id,sp),(t,sp//255)]
    for bs in blocklists():
        if len(bs)>=7: continue
        out.extend(classes(bs))
    assert all(sp%c==0 for M,c in out)
    assert sum(sp//c for M,c in out)==sp
    return out
'''
(work/"hclasses.py").write_text(src)
sys.path.insert(0,str(work))
import hclasses as h
import json
cc=h.getclasses()
(work/"hclasses.json").write_text(json.dumps(cc))
print("Sp8(2) classes:",len(cc),"size sum:",sum(47377612800//c for M,c in cc))
print("Centralizer orders with multiplicities:",sorted(h.Counter(c for M,c in cc).items()))
```
