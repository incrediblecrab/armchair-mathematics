```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

P = 65537
J = tuple(range(6))
rho = (0,0,1,4,9,15)
O = (0,)*6
slots = (1,2,3)
pairs = tuple(combinations(slots,2))

def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def add(f,a,v):
    x = f.get(a,0)+v
    if x:
        f[a] = x
    else:
        f.pop(a,None)

def U(f,k,S,q):
    g = {}
    for a,c in f.items():
        for j in J:
            extra = int(rho[j]==0) if j in S else k
            add(g,inc(a,j,k),c*(1+q*(rho[j]+17*(a[j]+extra))))
    return g

def E(f,l,I):
    g = {}
    for K in combinations(I,l):
        for a,c in f.items():
            b = a
            for j in K:
                b = inc(b,j,1)
            add(g,b,c)
    return g

def expanded(k,f,S,I,q):
    if k<=3:
        return U(f,k,S,q)
    g = {}
    for l in slots:
        for a,c in expanded(k-l,E(f,l,I),S,I,q).items():
            add(g,a,(-1)**(l-1)*c)
    return g

def check_lifts(S):
    I = tuple(j for j in J if j not in S)
    rules = {}
    for j in S:
        A = {inc(O,j,int(rho[j]!=0)):1}
        for h in I:
            B = {}
            for a,c in A.items():
                add(B,inc(a,j,1),c)
                add(B,inc(a,h,1),-c)
            A = B
        b = 3+int(rho[j]!=0)
        assert A.pop(inc(O,j,b))==1
        rules[j] = (b,A)

    def annihilated(f):
        for j in S:
            b,A = rules[j]
            while True:
                bad = next(((a,c) for a,c in f.items() if a[j]>=b),None)
                if bad is None:
                    break
                a,c = bad
                del f[a]
                a = inc(a,j,-b)
                for w,v in A.items():
                    add(f,tuple(x+y for x,y in zip(a,w)),-c*v)
        return not f

    count = 0
    for i,j in pairs:
        for a in (O,)+tuple(inc(O,h,1) for h in J):
            for q in (0,1,-1):
                f = {a:1}
                diff = U(U(f,j,S,q),i,S,q)
                for w,c in U(U(f,i,S,q),j,S,q).items():
                    add(diff,w,-c)
                for w,c in expanded(i+j,f,S,I,q).items():
                    add(diff,w,-17*q*(j-i)*c)
                assert annihilated(diff),(S,i,j,a,q)
                count += 1
    return count

@lru_cache(None)
def mons(d):
    return tuple((a,b,d-a-b) for a in range(d+1) for b in range(d-a+1))

def rankp(A):
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        if i!=r:
            A[[r,i]]=A[[i,r]]
        ids = r+nz[1:]
        if len(ids):
            c = A[ids,j]*pow(int(A[r,j]),-1,P)%P
            A[ids,j:] = (A[ids,j:]-c[:,None]*A[r,j:])%P
        r += 1
        if r==A.shape[0]:
            break
    return r

@lru_cache(None)
def koszul2(weights,d):
    rows = [(i,a) for i in slots for a in mons(d-i)]
    cols = [(i,j,a) for i,j in pairs for a in mons(d-i-j)]
    ix = {key:n for n,key in enumerate(rows)}
    A = np.zeros((len(rows),len(cols)),dtype=np.int64)
    for n,(i,j,a) in enumerate(cols):
        for h,c in enumerate(weights):
            A[ix[i,inc(a,h,j)],n] += c
            A[ix[j,inc(a,h,i)],n] -= c
    r = rankp(A%P)
    assert r==len(cols)-len(mons(d-6))
    return r

classes = Counter()
checks = 0
for S in combinations(J,3):
    checks += check_lifts(S)
    I = tuple(j for j in J if j not in S)
    roots = [((-1,) if rho[j] else ())+tuple(i for i in I if i<j) for j in S]
    for b in product(*(range(len(L)) for L in roots)):
        image = tuple(L[a] for L,a in zip(roots,b))
        weights = tuple(sorted(1+image.count(h) for h in I))
        shift = sum(rho[j]==0 for j in S)+sum(b)
        classes[weights,shift] += 1

print("Unsplit lifted Koszul identities: integer zero remainders",checks)
print("Branch count",sum(classes.values()),"weight types",sorted({w for w,s in classes}))
print("t   three-slot source   relation rank lower bound   pure rank upper bound")
for t in range(18):
    src = rel = 0
    for (w,s),count in classes.items():
        if s<=t:
            src += count*sum(len(mons(t-s-i)) for i in slots)
            rel += count*koszul2(w,t-s)
    print(t,src,rel,src-rel)
```
