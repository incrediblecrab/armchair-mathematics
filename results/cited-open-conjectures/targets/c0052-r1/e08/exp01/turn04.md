```python
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic

def blank(n):
    return [[0]*(n+1-i) for i in range(n+1)]

def oneblock(r):
    n,p=divmod(r,2)
    C=[r*comb(r-h,h)//(r-h) for h in range(n,-1,-1)]
    F=blank(n)
    for i,row in enumerate(F):
        h=n-1+p-i
        if h<0: continue
        L=comb(r-1-h,h)
        for j in range(len(row)):
            a=L*C[j]*C[n-i-j]
            assert a%r==0
            row[j]=a//r
    assert sum(map(sum,F))==comb(2*r,r)//(r+1)
    return F

def single(F,N):
    n,p=divmod(N,2)
    G=blank((N+1)//2)
    for i,row in enumerate(F):
        a=2*i+1-p
        for j,h in enumerate(row):
            if not h: continue
            b,c=2*j+p,2*(n-i-j)+p
            if a: G[i-p][j+p]+=a*h
            if b: G[i+1-p][j-1+p]+=b*h
            if c: G[i+1-p][j+p]+=c*h
    assert sum(map(sum,G))==(N+1)*sum(map(sum,F))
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
        if any(row):
            assert row==row[::-1]
            out.append((k,row))
    return out

@lru_cache(None)
def basis(d):
    return [[comb(d-2*k,j-k) for k in range(j)] for j in range(d//2+1)]

def qpoly(c):
    g=[]
    for j,w in enumerate(basis(len(c)-1)):
        g.append(c[j]-sum(a*b for a,b in zip(w,g)))
    return tuple((-v if j%2 else v) for j,v in enumerate(g))

def sig(q,pt):
    a,e=pt; y=q[0]
    if e:
        k=e
        for c in q[1:]:
            y=y*a+(c<<k); k+=e
    else:
        for c in q[1:]: y=y*a+c
    return (y>0)-(y<0)

@lru_cache(None)
def grid(bits):
    out=[]
    for k in range(-23,46):
        for v in range(1<<bits,2<<bits):
            a,e=v,max(0,bits-k)
            if k>bits: a<<=k-bits
            shift=min(e,(a&-a).bit_length()-1)
            out.append((a>>shift,e-shift))
    return out

def commonmesh(qs,m,pts):
    if not m: return ()
    s=(-1)**m
    if not all(q[-1]*s>0 and (q[0]>0 or (q[0]==0 and q[1]<0)) for q in qs):
        return None
    used=[]
    if m==1: return ()
    for pt in pts:
        if all(sig(q,pt)==-s for q in qs):
            s=-s; used.append(pt)
            if len(used)==m-1: return tuple(used)
    return None

def large(r,a,deadline):
    t=monotonic(); F=oneblock(r); N=r+a
    for v in range(r,N): F=single(F,v)
    totals=Counter(); prev={}
    for i in range(N//2+2):
        terms=pieces(F,N,i)
        if not terms: continue
        d=N//2+1-i; m=d//2
        qs=[qpoly(c) for _,c in terms]
        for bits in (-1,3,5,7):
            pts=prev.get(d%2,()) if bits<0 else grid(bits)
            cert=commonmesh(qs,m,pts)
            if cert is not None:
                totals['mesh_'+str(bits)]+=1
                prev[d%2]=cert
                break
        else:
            print('NEEDS EXACT ORDER',(r,a),'row',i,'d',d,'prefix counts',dict(totals),flush=True)
            return False
        totals['pieces_'+str(len(terms))]+=1
        if monotonic()>deadline:
            print('TIME boundary',(r,a),'last certified row',i,'counts',dict(totals),flush=True)
            return False
    print('PASS',(r,a),dict(totals),'seconds',round(monotonic()-t,2),flush=True)
    return True

deadline=monotonic()+274
for r,a in ((130,0),(124,6),(212,0),(200,12),(591,0),(585,6),(613,0),(601,12)):
    if not large(r,a,deadline): break
```
