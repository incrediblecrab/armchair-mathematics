```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="schett_b2_"))
src = r'''
from functools import lru_cache
from math import comb
from collections import defaultdict, Counter
from time import monotonic

@lru_cache(None)
def letter(h,r):
    if not r:
        return [(tuple(int(j==h) for j in range(3)),1)]
    out=defaultdict(int)
    for s in range(r):
        for a,v in letter((h+1)%3,s):
            for b,w in letter((h+2)%3,r-1-s):
                out[tuple(x+y for x,y in zip(a,b))]+=v*w
    return list(out.items())

@lru_cache(None)
def image(a,b,c,r):
    e=(a,b,c)
    if not r: return [(e,1)]
    if not any(e): return []
    h=next(j for j in range(3) if e[j])
    f=list(e); f[h]-=1
    out=defaultdict(int)
    for s in range(r+1):
        for A,v in letter(h,s):
            for B,w in image(*f,r-s):
                out[tuple(x+y for x,y in zip(A,B))]+=v*w
    return list(out.items())

def blank(n):
    return [[0]*(n+1-i) for i in range(n+1)]

@lru_cache(None)
def transition(N,i,j,r):
    n=N//2; p=N%2
    return [(A//2,B//2,w) for (A,B,C),w in
            image(2*i+1-p,2*j+p,2*(n-i-j)+p,r)]

def extend(F,N,r):
    out=blank((N+r)//2)
    for i,row in enumerate(F):
        for j,h in enumerate(row):
            if h:
                for k,l,w in transition(N,i,j,r):
                    out[k][l]+=w*h
    return out

def pieces(F,N,i):
    n=N//2; p=N%2; d=n+1-i
    out=[]
    for k in range(max(0,i-1),min(n,i+1)+1):
        row=[0]*(d+1); a=2*k+1-p
        for j,h in enumerate(F[k]):
            if not h: continue
            b=2*j+p; c=2*(n-k-j)+p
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
    d=len(c)-1
    g=[]
    for j,w in enumerate(basis(d)):
        g.append(c[j]-sum(a*b for a,b in zip(w,g)))
    return tuple((-v if j%2 else v) for j,v in enumerate(g)) # descending

def signat(q,pt):
    a,b=pt
    y=q[0]
    if b==1:
        for c in q[1:]: y=y*a+c
    else:
        z=b
        for c in q[1:]:
            y=y*a+c*z; z*=b
    return (y>0)-(y<0)

mesh=sorted({(h*(2**max(k,0)),4*(2**max(-k,0)))
             for k in range(-10,36) for h in range(4,8)},key=lambda x:x[0]/x[1])
last={}
def meshcert(rows,key):
    d=len(rows[0])-1; m=d//2
    if not m: return True
    qs=[qpoly(c) for c in rows]
    sg=(-1)**m
    if not all(q[-1]*sg>0 and (q[0]>0 or (m and q[0]==0 and q[1]<0)) for q in qs):
        return False
    if m==1: return True
    def check(grid):
        nonlocal sg
        sg=(-1)**m; used=[]
        for pt in grid:
            if all(signat(q,pt)==-sg for q in qs):
                used.append(pt); sg=-sg
                if len(used)==m-1:
                    last[key]=used
                    return True
        return False
    return check(last.get(key,())) or check(mesh)

def exact_order(rows):
    from sympy.polys.rootisolation import dup_isolate_real_roots_list
    from sympy import ZZ
    ps=[]
    for row in rows:
        f=list(reversed(row))
        while f and not f[0]: f.pop(0)
        ps.append(f)
    D=max(map(len,ps))-1
    iso=dup_isolate_real_roots_list(ps,ZZ,strict=True)
    order=[[-1]*(D+1-len(f)) for f in ps] # -1 represents a root at -infinity
    for j,(_,which) in enumerate(iso):
        for k,mult in which.items(): order[k].extend([j]*mult)
    if any(len(o)!=D for o in order): return False,('nonreal summand',iso,order)
    for j in range(D-1):
        if max(o[j] for o in order)>min(o[j+1] for o in order):
            return False,('gap',j+1,iso,order)
    return True,None

def failure(alpha,i,terms,why):
    import sympy as sp
    x=sp.Symbol('t')
    c=list(map(sum,zip(*(r for _,r in terms))))
    f=sp.Poly.from_list(c[::-1],x,domain=sp.QQ)
    sf=f.sqf_part()
    st=sf.sturm()
    def V(left):
        s=[sp.sign(p.LC())*((-1)**p.degree() if left else 1) for p in st]
        return sum(a!=b for a,b in zip(s,s[1:]))
    print('FAIL prefix, i:',alpha,i,'pieces ascending:',terms,'reason:',why,
          'sum ascending:',c,'squarefree degree:',sf.degree(),
          'Sturm V(-inf),V(+inf):',(V(True),V(False)),flush=True)

def small(lo,hi):
    start=monotonic(); counts=Counter()
    def visit(alpha,N,F):
        if N>=lo:
            wt=1 if N<=1 else 2
            counts['prefixes']+=wt
            verify=extend(F,N,2) if N<=7 else None
            for i in range(N//2+2):
                terms=pieces(F,N,i); rows=[r for k,r in terms]
                if verify is not None:
                    assert (list(map(sum,zip(*rows))) if rows else [0]*len(verify[i]))==verify[i]
                if not rows: continue
                assert all(row==row[::-1] for row in rows)
                counts['rows']+=wt
                passed=meshcert(rows,(N,i))
                if not passed or N<=7:
                    ok,why=exact_order(rows)
                    if not ok:
                        assert not passed
                        failure(alpha,i,terms,why)
                        return False
                    if not passed: counts['fallback']+=wt
                counts['pieces'+str(len(rows))]+=wt
        for r in range(1,hi-N+1):
            if not visit(alpha+(r,),N+r,extend(F,N,r)): return False
        return True
    # F_(1,r-1) = F_(r) since X_u=x+uY_u Z_u. Subsequent blocks agree too.
    if lo<=1:
        if not visit((1,),1,[[1]]) : return
    else:
        for r in range(2,hi+1):
            if not visit((r,),r,extend([[1]],0,r)): break
        print('sizes',lo,hi,dict(counts),'seconds',round(monotonic()-start,2),flush=True)
'''
(work/"testb2.py").write_text(src)
sys.path.insert(0,str(work))
import testb2 as b
print("module:",work,flush=True)
# Handle N=1 on its own; for N>=2 visit just the canonical prefixes.
terms=b.pieces([[1]],1,0)
print("N=1:",[(i,b.pieces([[1]],1,i)) for i in (0,1)],flush=True)
b.small(2,12)
```
