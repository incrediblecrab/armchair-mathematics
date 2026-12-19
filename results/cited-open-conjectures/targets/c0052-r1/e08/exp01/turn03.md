```python
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
from time import monotonic
import sympy as sp
from sympy.polys.rootisolation import dup_isolate_real_roots_list

def blank(n):
    return [[0]*(n+1-i) for i in range(n+1)]

@lru_cache(None)
def letter(h,r):
    if r==0: return [(tuple(int(j==h) for j in range(3)),1)]
    out=defaultdict(int)
    for s in range(r):
        for a,v in letter((h+1)%3,s):
            for b,w in letter((h+2)%3,r-1-s):
                out[tuple(x+y for x,y in zip(a,b))]+=v*w
    return list(out.items())

@lru_cache(None)
def image(e,r):
    if r==0: return [(e,1)]
    if not any(e): return []
    h=next(j for j in range(3) if e[j])
    f=list(e); f[h]-=1; f=tuple(f)
    out=defaultdict(int)
    for s in range(r+1):
        for a,v in letter(h,s):
            for b,w in image(f,r-s):
                out[tuple(x+y for x,y in zip(a,b))]+=v*w
    return list(out.items())

@lru_cache(None)
def transition(N,i,j,r):
    n,p=divmod(N,2)
    return [(a//2,b//2,w) for (a,b,c),w in
            image((2*i+1-p,2*j+p,2*(n-i-j)+p),r)]

def extend(F,N,r):
    G=blank((N+r)//2)
    for i,row in enumerate(F):
        for j,h in enumerate(row):
            if h:
                for k,l,w in transition(N,i,j,r):
                    G[k][l]+=w*h
    return G

def pieces(F,N,i):
    n,p=divmod(N,2); d=n+1-i; out=[]
    for k in range(max(0,i-1),min(n,i+1)+1):
        row=[0]*(d+1); a=2*k+1-p
        for j,h in enumerate(F[k]):
            if not h: continue
            b,c=2*j+p,2*(n-k-j)+p
            if k==i+1:
                row[j+1]+=comb(a,2)*h
            elif k==i:
                row[j]+=(a+b+a*b)*h
                row[j+1]+=(a+c+a*c)*h
            else:
                row[j]+=(b+c+b*c)*h
                if b>=2: row[j-1]+=comb(b,2)*h
                if c>=2: row[j+1]+=comb(c,2)*h
        if any(row): out.append((k,row))
    return out

@lru_cache(None)
def basis(d):
    return [[comb(d-2*k,j-k) for k in range(j)] for j in range(d//2+1)]

def qpoly(c):
    g=[]
    for j,w in enumerate(basis(len(c)-1)):
        g.append(c[j]-sum(a*b for a,b in zip(w,g)))
    return tuple((-v if j%2 else v) for j,v in enumerate(g))

def signat(q,pt):
    a,b=pt; y=q[0]; z=b
    for c in q[1:]:
        y=y*a+c*z; z*=b
    return (y>0)-(y<0)

mesh=[(h<<max(k,0),4<<max(-k,0)) for k in range(-10,36) for h in range(4,8)]
last={}
def meshcert(rows,key):
    m=(len(rows[0])-1)//2
    if not m: return True
    qs=[qpoly(c) for c in rows]
    if not all(q[-1]*(-1)**m>0 and (q[0]>0 or (q[0]==0 and q[1]<0)) for q in qs):
        return False
    if m==1: return True
    for grid in (last.get(key,()),mesh):
        sg=(-1)**m; used=[]
        for pt in grid:
            if all(signat(q,pt)==-sg for q in qs):
                used.append(pt); sg=-sg
                if len(used)==m-1:
                    last[key]=used
                    return True
    return False

def exact_order(rows):
    ps=[list(reversed(c[:next(j for j in range(len(c)-1,-1,-1) if c[j])+1])) for c in rows]
    D=max(map(len,ps))-1
    iso=dup_isolate_real_roots_list(ps,sp.ZZ,strict=True)
    order=[[-1]*(D+1-len(f)) for f in ps]
    for j,(_,which) in enumerate(iso):
        for k,mult in which.items(): order[k].extend([j]*mult)
    if any(len(o)!=D for o in order): return False,('nonreal',iso,order)
    for j in range(D-1):
        if max(o[j] for o in order)>min(o[j+1] for o in order):
            return False,('gap',j+1,iso,order)
    return True,None

def failure(alpha,i,terms,why):
    c=list(map(sum,zip(*(r for _,r in terms))))
    f=sp.Poly.from_list(c[::-1],sp.Symbol('t'),domain=sp.QQ)
    sf=f.sqf_part(); st=sf.sturm()
    def V(left):
        signs=[sp.sign(p.LC())*((-1)**p.degree() if left else 1) for p in st]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    print('FAIL',alpha,i,'pieces ascending',terms,'certificate',why,'sum ascending',c,
          'squarefree degree',sf.degree(),'Sturm variations',V(True),V(False),flush=True)

start=monotonic(); counts=Counter()
def visit(alpha,N,F):
    if N>=13:
        counts['prefixes']+=2
        for i in range(N//2+2):
            terms=pieces(F,N,i); rows=[r for k,r in terms]
            if not rows: continue
            assert all(row==row[::-1] for row in rows)
            counts['rows']+=2
            if not meshcert(rows,(N,i)):
                ok,why=exact_order(rows)
                if not ok:
                    failure(alpha,i,terms,why)
                    return False
                counts['fallback']+=2
            counts['pieces'+str(len(rows))]+=2
    for r in range(1,18-N):
        if not visit(alpha+(r,),N+r,extend(F,N,r)): return False
    return True

for r in range(2,18):
    if not visit((r,),r,extend([[1]],0,r)): break
else:
    print('N=13..17 all pass',dict(counts),'seconds',round(monotonic()-start,2),flush=True)
```
