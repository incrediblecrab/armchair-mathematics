```python
from pathlib import Path
import sys
work = Path("/tmp/schett_b2_koeoyn30")
sys.path.insert(0,str(work))
import testb2 as b
b.small(13,17)

src = r'''
from math import comb
from testb2 import blank, pieces, qpoly
from functools import lru_cache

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
    return G

def prefix(r,a):
    F=oneblock(r)
    for N in range(r,r+a): F=single(F,N)
    return F

# Dyadic test point represented as (numerator, log2(denominator)).
def sig(q,pt):
    a,e=pt
    y=q[0]
    if e:
        k=e
        for c in q[1:]:
            y=y*a+(c<<k)
            k+=e
    else:
        for c in q[1:]: y=y*a+c
    return (y>0)-(y<0)

@lru_cache(None)
def grid(bits):
    out=[]
    for k in range(-28,53):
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
            s=-s
            used.append(pt)
            if len(used)==m-1: return tuple(used)
    return None

def large(r,a):
    import time
    from collections import Counter
    t=time.monotonic()
    N=r+a; F=prefix(r,a); totals=Counter()
    for i in range(N//2+2):
        terms=pieces(F,N,i)
        if not terms: continue
        rows=[c for _,c in terms]
        assert all(c==c[::-1] for c in rows)
        qs=[qpoly(c) for c in rows]; m=(len(rows[0])-1)//2
        for bits in (3,5,7):
            cert=commonmesh(qs,m,grid(bits))
            if cert is not None:
                totals['mesh_bits_'+str(bits)]+=1
                break
        else:
            print('unresolved by mesh:',(r,a),i,'degree',len(rows[0])-1,
                  'previous',dict(totals),'secs',round(time.monotonic()-t,2),flush=True)
            return i
        totals['pieces_'+str(len(terms))]+=1
    print('large pass',(r,a),dict(totals),'secs',round(time.monotonic()-t,2),flush=True)
'''
(work/"bigb2.py").write_text(src)
import bigb2 as g
for r in range(1,16):
    assert g.oneblock(r)==b.extend([[1]],0,r)
    for a in range(3):
        F=g.prefix(r,a)
        assert g.single(F,r+a)==b.extend(F,r+a,1)
g.large(130,0)
```
