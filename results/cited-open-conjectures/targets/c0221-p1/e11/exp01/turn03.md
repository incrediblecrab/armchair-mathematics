```python
from collections import defaultdict, deque
from functools import lru_cache
from math import gcd, lcm

@lru_cache(None)
def tails(s, total, lo=0):
    if s == 0:
        return ((),) if total == 0 else ()
    hi = (total-s*(s-1)//2)//s
    return tuple((v,)+t for v in range(lo,hi+1) for t in tails(s-1,total-v,v+1))

def coords(n,d):
    extra = d-(n-2)*(n-3)//2
    return [(a,b)+t for a in range(extra//2+1) for b in range(a,extra-a+1)
            for t in tails(n-2,d-a-b)]

def sign(t):
    return (-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])

def delta(t):
    return sign(t) if sorted(t)==list(range(len(t))) else 0

def pencil(n):
    d=n*(n-1)//2-5
    basis=coords(n,d)
    ix={t:i for i,t in enumerate(basis)}
    H=[delta((a+2,b+3,*t))-delta((a+3,b+2,*t)) for a,b,*t in basis]
    A=[]; C=[]
    def record(terms):
        u=defaultdict(int); v=defaultdict(int)
        for t,s,h in terms:
            j=ix[t]; u[j]+=s; v[j]+=s*h
        A.append({j:x for j,x in u.items() if x})
        C.append({j:x for j,x in v.items() if x})
    for k in range(1,d+1):
        for t in coords(n,d-k):
            terms=[]
            for j in range(n):
                e=list(t); e[j]+=k; c=e[2:]
                if len(set(c))==len(c):
                    terms.append((tuple(sorted(e[:2])+sorted(c)),sign(c),t[j]+(j<2)))
            record(terms)
    for k in range(d+1):
        for a in range(d-k-(n-1)*(n-2)//2+1):
            for t in tails(n-1,d-k-a):
                record((tuple(sorted((a,b+k)))+t[:j]+t[j+1:],(-1)**j,b)
                       for j,b in enumerate(t))
    return A,C,H

def mv(M,h):
    return [sum(v*h[j] for j,v in row.items()) for row in M]

def prim(t):
    g=0
    for v in t.values():
        g=gcd(g,v)
        if g==1: return t
    return {j:v//g for j,v in t.items()} if g else t

def eliminate(t,e,j):
    a,b=e[j],t[j]
    g=gcd(a,b); a//=g; b//=g
    out={k:a*v for k,v in t.items()}
    for k,v in e.items():
        w=out.get(k,0)-b*v
        if w: out[k]=w
        else: out.pop(k,None)
    return prim(out)

def select(A,p):
    R=[]; P=[]; E={}; det=1
    for i in sorted(range(len(A)),key=lambda i:(len(A[i]),i)):
        t={j:v%p for j,v in A[i].items() if v%p}
        while t:
            j=min(t); a=t[j]
            if j not in E:
                R.append(i); P.append(j); det=det*a%p
                inv=pow(a,-1,p)
                E[j]={k:v*inv%p for k,v in t.items()}
                break
            for k,v in E[j].items():
                w=(t.get(k,0)-a*v)%p
                if w: t[k]=w
                else: t.pop(k,None)
    return R,sorted(P),det*sign(P)%p

def run(n):
    A,C,H=pencil(n); m=len(H)
    assert any(H) and not any(mv(A,H))
    R,P,det=select(A,1009)
    pset=set(P); free=[j for j in range(m) if j not in pset]
    print("n,shape,rank lower bound,free,minor mod 1009:",
          n,(len(A),m),len(P),free,det,flush=True)
    # Exact elimination on the selected rows, carrying C and the free columns of A.
    E={}
    for i in R:
        t={j if j in pset else 2*m+j:v for j,v in A[i].items()}
        t.update({m+j:v for j,v in C[i].items()})
        while (j:=min(t)) in E:
            t=eliminate(t,E[j],j)
        assert j in pset
        E[j]=t
    for j in reversed(P):
        t=E[j]
        for k in sorted(k for k in t if j<k<m):
            if k in t: t=eliminate(t,E[k],k)
        assert not any(j<k<m for k in t)
        E[j]=t
    g=lcm(*(abs(E[j][j]) for j in P))
    F=[{} for _ in range(m)]
    roots=[[g*int(j==f) for j in range(m)] for f in free]
    for j in P:
        t=E[j]; scale=-(g//t[j])
        F[j]={k-m:scale*v for k,v in t.items() if m<=k<2*m}
        for f,z in zip(free,roots): z[j]=scale*t.get(2*m+f,0)
    assert all(not any(mv(A,z)) for z in roots)
    def advance(v):
        u=mv(F,v)
        err=[a+g*c for a,c in zip(mv(A,u),mv(C,v))]
        return u,err
    _,err=advance(H)
    assert not any(err)
    print("exact classical nullity, nonzero CH rows, H first-order residual, scale:",
          len(roots),sum(map(bool,mv(C,H))),sum(map(bool,err)),g,flush=True)
    # F=-g W^{-1} C_R on the pivots, zero on free coordinates.
    # Check A F=-g C on the smallest F-stable space containing the roots.
    span={}; todo=deque(); increments=[]
    def insert(v,level):
        t=prim({j:u for j,u in enumerate(v) if u})
        while t:
            j=min(t)
            if j not in span:
                span[j]=t
                z=[0]*m
                for k,u in t.items(): z[k]=u
                todo.append((z,level))
                if level==len(increments): increments.append(0)
                increments[level]+=1
                return
            t=eliminate(t,span[j],j)
    for z in roots: insert(z,0)
    while todo:
        v,level=todo.popleft()
        u,err=advance(v)
        if any(err):
            i=next(i for i,e in enumerate(err) if e)
            print("OBSTRUCTION n,level,row,residual:",n,level,i,err[i],flush=True)
            return
        insert(u,level+1)
    print("FORMAL EQUALITY n,rank,nullity,Krylov increments:",n,len(P),len(free),increments,flush=True)

for n in range(6,11):
    run(n)
```
