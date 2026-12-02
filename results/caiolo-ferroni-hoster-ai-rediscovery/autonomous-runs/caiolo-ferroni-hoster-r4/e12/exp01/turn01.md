```python
import os, tempfile, shutil
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="fourflats-", dir=".")).resolve()
src = r'''
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def basis(vs):
    piv = {}
    for v in vs:
        while v:
            i = v.bit_length()-1
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return tuple(piv[i] for i in sorted(piv))

def kernel(rows, n):
    piv = basis(rows)
    free = ((1<<n)-1) ^ sum(1<<(v.bit_length()-1) for v in piv)
    out = []
    while free:
        v = free & -free
        free ^= v
        for w in piv:
            if (v&w).bit_count() & 1:
                v |= 1<<(w.bit_length()-1)
        out.append(v)
    return tuple(out)

def image(v, cols):
    t = 0
    while v:
        b = v & -v
        t ^= cols[b.bit_length()-1]
        v ^= b
    return t

def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    v=0
    while b:
        if b&1: v ^= a
        a <<= 1
        b >>= 1
    return v

def power(p,k):
    a=1
    for _ in range(k): a=mul(a,p)
    return a

def irreducibles(m):
    return [p for d in range(1,m+1) for p in range(1<<d,2<<d)
            if all(rem(p,b) for e in range(1,d//2+1) for b in range(1<<e,2<<e))]

def companion(p):
    d=p.bit_length()-1
    return tuple(rem(2<<i,p) for i in range(d))

def graphs(cols):
    m=len(cols)
    E=tuple(1<<i for i in range(m))
    return 2*m,(E,tuple(v<<m for v in E),tuple(v^(v<<m) for v in E),
                tuple(v^(w<<m) for v,w in zip(E,cols)))

def direct(blocks):
    n=0
    cols=[]
    for p,k in blocks:
        b=companion(power(p,k))
        cols.extend(v<<n for v in b)
        n+=len(b)
    return tuple(cols)

def perp(X):
    n,A=X
    return n,tuple(kernel(a,n) for a in A)

def cox(X):
    n,A=X
    U=sum(A,())
    N=len(U)
    R=kernel([sum(((u>>j)&1)<<i for i,u in enumerate(U)) for j in range(n)],N)
    n1=len(R)
    b=[]
    off=0
    for a in A:
        b.append(kernel([sum(((u>>j)&1)<<i for i,u in enumerate(R))
                         for j in range(off,off+len(a))],n1))
        off+=len(a)
    return n1,tuple(b)

def string(n, pair):
    i,j=pair
    k,l=sorted(set(range(4))-{i,j})
    A=[None]*4
    for start,u,v in [(0,i,j),(1,k,l)]:
        A[u]=tuple(1<<a for a in range(start,n,2))
        A[v]=tuple((1<<a)^((1<<a)>>1) for a in range(start,n,2))
    return n,tuple(A)

def catalog(maxn):
    L=[]
    for d,starts in [(1,list(combinations(range(4),3))),(2,[tuple(range(4))])]:
        for ix,S in enumerate(starts):
            X=1,tuple((1,) if i in S else () for i in range(4))
            while X[0]<=maxn:
                n=X[0]
                L.append((('cox',d,ix,n),X))
                L.append((('cox',-d,ix,n),perp(X)))
                X=cox(X)
    for n in range(1,maxn+1):
        for P in combinations(range(4),2):
            L.append((('str',n,P),string(n,P)))
    for p in irreducibles(maxn//2):
        d=p.bit_length()-1
        if d==1: continue
        for k in range(1,maxn//(2*d)+1):
            L.append((('reg',p,k),graphs(companion(power(p,k)))))
    return sorted(L,key=lambda z:(z[1][0],z[0]))

@cache
def hom(X,Y):
    n,A=X
    m,B=Y
    rows=[]
    for a,b in zip(A,B):
        for t in kernel(b,m):
            for u in a:
                rows.append(sum(t<<(i*m) for i in range(n) if u>>i&1))
    return kernel(rows,n*m)

def hyper(X,h):
    n,A=X
    p=h.bit_length()-1
    def cut(a):
        u=next((v for v in a if (v&h).bit_count()%2),0)
        return tuple((w&((1<<p)-1))^((w>>(p+1))<<p)
                     for v in a if v!=u
                     for w in [v^u if (v&h).bit_count()%2 else v])
    return n-1,tuple(cut(a) for a in A)

def spaces(n):
    for k in range(n+1):
        for P in combinations(range(n),k):
            free=[[j for j in range(p) if j not in P] for p in P]
            for z in range(1<<sum(map(len,free))):
                rows=[]
                for p,J in zip(P,free):
                    v=1<<p
                    for j in J:
                        v |= (z&1)<<j
                        z >>= 1
                    rows.append(v)
                yield tuple(rows)
'''
(work/"four.py").write_text(src)
exec(compile(src,"four.py","exec"))
lib=catalog(12)
print("work", str(work), "compiler", shutil.which("g++") or shutil.which("clang++"), flush=True)
print("indecomposable catalog by ambient dimension", sorted(Counter(X[0] for _,X in lib).items()))
S=list(spaces(6))
for K in ((3,),(2,1),(1,1,1)):
    T=direct([(7,k) for k in K])
    X=graphs(T)
    inv=Counter(len(s) for s in S if len(basis(s+tuple(image(v,T) for v in s)))==len(s))
    deck=Counter()
    for h in range(1,1<<12):
        n,A=hyper(X,h)
        deck[tuple(sorted(map(len,A))),len(basis(sum(A,())))] += 1
    print("p blocks",K,"invariant S by dimension",tuple(inv[i] for i in range(7)),
          "ambient hyperplane profiles",sorted(deck.items()),flush=True)
```
