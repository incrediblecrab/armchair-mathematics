```python
from itertools import combinations
from collections import Counter
import base64, json, zlib
import numpy as np

def image(cols, x):
    y = 0
    while x:
        b = x & -x
        y ^= cols[b.bit_length()-1]
        x ^= b
    return y

def mul(a,b):
    return tuple(image(a,x) for x in b)

def pmul(a,b):
    return image(tuple(a<<i for i in range(b.bit_length())), b)

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def kernel(cols):
    piv = {}
    out = []
    for i,x in enumerate(cols):
        w = 1<<i
        while x and x.bit_length() in piv:
            y,v = piv[x.bit_length()]
            x ^= y
            w ^= v
        if x:
            piv[x.bit_length()] = x,w
        else:
            out.append(w)
    return out

def basis(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return list(piv.values())

I = tuple(1<<j for j in range(8))
pairs = list(combinations(range(8),2))
def rows(v):
    a = [0]*8
    for i,(r,s) in enumerate(pairs):
        if v>>i&1:
            a[r] ^= 1<<s
            a[s] ^= 1<<r
    return a

def pull(v,M):
    a = rows(v)
    u = [image(a,m) for m in M]
    return sum(((u[r]&M[s]).bit_count()%2)<<i for i,(r,s) in enumerate(pairs))

def sympbasis(v):
    a = rows(v)
    V = list(I)
    S = []
    while V:
        x = V.pop(0)
        rx = image(a,x)
        y = next((y for y in V if (rx&y).bit_count()%2),0)
        if not y:
            return None
        V.remove(y)
        ry = image(a,y)
        V = [z ^ (x if (ry&z).bit_count()%2 else 0)
               ^ (y if (rx&z).bit_count()%2 else 0) for z in V]
        S.extend((x,y))
    return S

def action(M,X):
    y = np.zeros_like(X)
    for k in range(0,len(M),8):
        t = [0]
        for c in M[k:k+8]:
            t += [z^c for z in t]
        y ^= np.asarray(t,dtype=X.dtype)[(X>>k)&255]
    return y

ir = []
opts = []
for f in range(3,512,2):
    if any(not rem(f,h) for h in ir if 2*(h.bit_length()-1)<=f.bit_length()-1):
        continue
    ir.append(f)
    p = 1
    for k in range(1,8//(f.bit_length()-1)+1):
        p = pmul(p,f)
        opts.append((f,k,p,p.bit_length()-1))

def types(start,left,bs):
    if not left:
        c = Counter((f,k) for f,k,p,d in bs)
        if all(c[int(bin(f)[2:][::-1],2),k]==v for (f,k),v in c.items()):
            yield bs
    else:
        for i in range(start,len(opts)):
            if opts[i][3]<=left:
                yield from types(i,left-opts[i][3],bs+[opts[i]])

def classes(bs):
    A,starts = [],[]
    for f,k,p,d in bs:
        s = len(A)
        starts.append(s)
        A.extend((1<<(s+i+1) if i+1<d else (p^(1<<d))<<s) for i in range(d))
    B = kernel([pull(1<<j,A)^(1<<j) for j in range(28)])
    if not B:
        return
    piv = {}
    for i,x in enumerate(B):
        w = 1<<i
        while x.bit_length() in piv:
            y,v = piv[x.bit_length()]
            x ^= y
            w ^= v
        piv[x.bit_length()] = x,w
    def coords(x):
        w = 0
        while x:
            y,v = piv[x.bit_length()]
            x ^= y
            w ^= v
        return w

    # GL-centralizer: module automorphisms of the primary cyclic blocks.
    dim = sum((f.bit_length()-1)*min(k,l) for f,k,p,d in bs for g,l,_,_ in bs if f==g)
    C = 1<<dim
    for (f,k),m in Counter((f,k) for f,k,_,_ in bs).items():
        for i in range(1,m+1):
            t = 1<<(i*(f.bit_length()-1))
            assert C%t == 0
            C = (C//t)*(t-1)
    gen = set()
    for i,(f,k,p,d) in enumerate(bs):
        for j,(g,l,h,e) in enumerate(bs):
            if f!=g:
                continue
            if i==j:
                images = [u for u in range(1,1<<d) if rem(u,f)]
            else:
                images = basis(u for u in range(1,1<<d) if not rem(pmul(u,h),p))
            for u in images:
                L = list(I)
                w = u<<starts[i]
                for t in range(e):
                    pos = starts[j]+t
                    L[pos] = (0 if i==j else L[pos])^w
                    w = image(A,w)
                V = tuple(coords(pull(b,L)) for b in B)
                if any(c!=1<<r for r,c in enumerate(V)):
                    gen.add(V)

    X = np.arange(1<<len(B),dtype=np.uint32)
    perms = [action(M,X) for M in sorted(gen)]
    labels = X.copy()
    while True:
        old = labels.copy()
        for perm in perms:
            np.minimum(labels,labels[perm],out=labels)
        labels = labels[labels]
        if np.array_equal(old,labels):
            break
    reps,sizes = np.unique(labels,return_counts=True)
    for r,size in zip(reps,sizes):
        S = sympbasis(image(B,int(r)))
        if S is not None:
            size = int(size)
            assert C%size == 0
            inv = {image(S,x):x for x in range(256)}
            yield mul(tuple(inv[x] for x in I),mul(A,S)), C//size

H = 47377612800
t = (1,3,*I[2:])
cc = [(I,H),(t,H//255)]
for bs in types(0,8,[]):
    if len(bs)<7:
        cc.extend(classes(bs))
J = sum(1<<pairs.index((i,i+1)) for i in range(0,8,2))
assert all(pull(J,M)==J and H%c==0 for M,c in cc)
assert sum(H//c for M,c in cc)==H
print("Sp8(2) classes, size sum:",len(cc),sum(H//c for M,c in cc))
print("Representatives (hex columns) and centralizers, zlib/base85:")
print(base64.b85encode(zlib.compress(json.dumps([(bytes(M).hex(),c) for M,c in cc],
      separators=(',',':')).encode(),9)).decode())
```
