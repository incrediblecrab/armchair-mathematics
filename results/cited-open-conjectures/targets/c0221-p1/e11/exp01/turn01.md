```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="vandermonde_lift_", dir="."))
source = r'''
from collections import defaultdict
from functools import lru_cache
from math import gcd
from fractions import Fraction

@lru_cache(None)
def tails(length, total, lo=0):
    if length == 0:
        return ((),) if total == 0 else ()
    top = (total - length*(length-1)//2)//length
    return tuple((v,)+t for v in range(lo, top+1)
                 for t in tails(length-1, total-v, v+1))

def coords(n, d):
    spare = d-(n-2)*(n-3)//2
    return [(a,b)+t for a in range(spare//2+1)
            for b in range(a,spare-a+1) for t in tails(n-2,d-a-b)]

def sign(t):
    return (-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])

def delta(t):
    return sign(t) if sorted(t)==list(range(len(t))) else 0

def pencil(n):
    d=n*(n-1)//2-5
    basis=coords(n,d)
    ix={t:i for i,t in enumerate(basis)}
    # Coordinates are actual divided-power coefficients at y_1 z_2.
    H=[delta((a+2,b+3,*t))-delta((a+3,b+2,*t)) for a,b,*t in basis]
    labels=[]; A=[]; C=[]
    def record(label,terms):
        u=defaultdict(int); v=defaultdict(int)
        for t,s,h in terms:
            j=ix[t]; u[j]+=s; v[j]+=s*h
        labels.append(label)
        A.append({j:x for j,x in u.items() if x})
        C.append({j:x for j,x in v.items() if x})
    for k in range(1,d+1):
        for t in coords(n,d-k):
            terms=[]
            for j in range(n):
                e=list(t); e[j]+=k
                c=e[2:]
                if len(set(c))==len(c):
                    terms.append((tuple(sorted(e[:2])+sorted(c)),sign(c),t[j]+(j<2)))
            record(('x',k,t),terms)
    # D_(k,0,1), coefficient at y_1; D_(k,1,0) is equivalent by swap.
    # D_(k,1,1) vanishes: same-column marks are absent in the swap-minus block.
    for k in range(d+1):
        spare=d-k-(n-1)*(n-2)//2
        for a in range(spare+1):
            for t in tails(n-1,d-k-a):
                terms=[]
                for j,b in enumerate(t):
                    key=tuple(sorted((a,b+k)))+t[:j]+t[j+1:]
                    terms.append((key,(-1)**j,b))
                record(('z',k,(a,)+t),terms)
    return basis,labels,A,C,H

def mv(M,h):
    return [sum(x*h[j] for j,x in row.items()) for row in M]

def primitive(row):
    g=0
    for v in row.values(): g=gcd(g,v)
    return {j:v//g for j,v in row.items()} if g>1 else row

def axpy(row,e,f,h):
    # Return primitive(f*row-h*e), preserving exact row relations.
    g=gcd(f,h); f//=g; h//=g
    out={j:f*v for j,v in row.items()}
    for j,v in e.items():
        w=out.get(j,0)-h*v
        if w: out[j]=w
        else: out.pop(j,None)
    return primitive(out)

def first_order(A,C,H):
    m=len(H); ch=mv(C,H)
    piv={}; selected=[]; bad=[]
    for i in sorted(range(len(A)),key=lambda i:(len(A[i]),i)):
        row=A[i].copy()
        if ch[i]: row[m]=ch[i]
        while row:
            j=min(row)
            if j==m:
                bad.append((i,row[m])); break
            if j not in piv:
                piv[j]=row; selected.append((i,j)); break
            e=piv[j]; row=axpy(row,e,e[j],row[j])
    free=sorted(set(range(m))-piv.keys())
    if not bad:
        u=[Fraction(0)]*m
        for j in sorted(piv,reverse=True):
            e=piv[j]
            u[j]=(-Fraction(e.get(m,0))-sum(v*u[c] for c,v in e.items()
                                             if c!=j and c!=m))/e[j]
        assert all(x+y==0 for x,y in zip(mv(A,u),ch))
    return selected,free,bad
'''
path = work/"lift.py"
path.write_text(source)
print("MODULE",path,flush=True)
exec(compile(source,str(path),"exec"))
for n in range(6,11):
    B,L,A,C,H=pencil(n)
    assert any(H) and not any(mv(A,H))
    sel,free,bad=first_order(A,C,H)
    print("n, rows, columns, rank_Q(A), free columns, nnz(H), nnz(CH), inconsistent rows:",
          n,len(L),len(B),len(sel),free,sum(map(bool,H)),
          sum(map(bool,mv(C,H))),len(bad),flush=True)
    if bad:
        print("first inconsistent row:",bad[0],L[bad[0][0]],flush=True)
```

