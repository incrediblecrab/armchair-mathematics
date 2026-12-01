```python
from pathlib import Path
src = r'''
from math import comb, gcd
from functools import cache
from collections import Counter

# Each lattice type is indexed by the census of its strict lower flats,
# classified by the isomorphism data needed for flag enumeration.
rows=[{}]; ranks=[0]; ids={():0}
def node(c):
    k=tuple(sorted((i,m) for i,m in c.items() if m))
    if k not in ids:
        ids[k]=len(rows)
        rows.append(dict(k)); ranks.append(1+max(ranks[i] for i,m in k))
    return ids[k]
@cache
def chooseq(n,k,q):
    if k==0 or k==n:return 1
    return chooseq(n-1,k-1,q)+q**k*chooseq(n-1,k,q)
@cache
def PG(r,q):
    return node({PG(j,q):chooseq(r,j,q) for j in range(r)}) if r else 0
@cache
def U(r,n):
    if not r:return 0
    return node({PG(j,1):comb(n,j) for j in range(r)})
@cache
def AG(r,q):
    if r<2:return PG(r,1)
    return node({0:1,**{AG(j,q):q**(r-j)*chooseq(r-1,j-1,q) for j in range(1,r)}})
def prod(a,b):
    if a>b:a,b=b,a
    return _prod(a,b)
@cache
def _prod(a,b):
    if a==0:return b
    c=Counter()
    for i,m in (*rows[a].items(),(a,1)):
        for j,n in (*rows[b].items(),(b,1)):
            if (i,j)!=(a,b):c[prod(i,j)]+=m*n
    return node(c)
@cache
def trunc(a,r):
    assert 0<r<=ranks[a]
    return a if r==ranks[a] else node({j:m for j,m in rows[a].items() if ranks[j]<r})
def extend(a,k,r=None):
    if r is None:r=ranks[a]
    return trunc(prod(a,U(min(k,r),k)),r)
@cache
def basis(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@cache
def gamma(a,aug=False):
    if not a:return (1,)
    r=ranks[a]; e=0 if aug else 1
    out=[0]*((r-e)//2+1)
    for j,m in rows[a].items():
        d=r-ranks[j]
        m*=(-1)**(d-1)
        for i,b in enumerate(basis(d-e)):
            for h,v in enumerate(gamma(j,True)):
                out[i+h]+=m*b*v
    return tuple(out)
def primitive(p):
    while p and not p[-1]:p.pop()
    if not p:return []
    g=gcd(*p)
    return [v//g for v in p]
def sturm(p):
    p=primitive(list(p))
    if not p:return []
    q=primitive([i*v for i,v in enumerate(p) if i])
    seq=[p]
    while q:
        seq.append(q)
        while len(p)>=len(q):
            a=p[-1]; b=q[-1]; g=gcd(a,b); a=a//g*(1 if b>0 else -1); b=abs(b)//g
            p=primitive([b*u-a*v for u,v in zip(p,[0]*(len(p)-len(q))+q)])
        p,q=q,[-v for v in p]
    return seq
def nonreal(p):
    s=sturm(p)
    if not s:return False
    def var(a):return sum(u*v<0 for u,v in zip(a,a[1:]))
    left=var([(-1)**(len(q)-1)*q[-1] for q in s])
    right=var([q[-1] for q in s])
    return left-right!=len(s[0])-len(s[-1])
'''
p=Path("cfh_search.py")
if not p.exists():p.write_text(src)
from cfh_search import *
print("U(3,4)",gamma(U(3,4)))
for r in (5,8,11):
    for name,a in [("PG2",PG(r,2)),("AG3",AG(r,3)),("uniform",U(r,2*r))]:
        g=gamma(a)
        print(name,r,g,nonreal(g))
print("counterexample test",nonreal((4,19,23)))
```
