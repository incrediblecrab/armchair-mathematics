```python
from pathlib import Path
w = Path("n54_exact")
w.mkdir(exist_ok=True)
src = r'''
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
from sympy import factorint, primerange

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(n)))

@lru_cache(None)
def residues(p):
    return {i*i%p for i in range(1,p)}

def sc(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v^=1
    if p==2:
        return v | ({1:0,3:3,5:2,7:1}[n%8]<<1)
    return v | (2*(n%p not in residues(p)))

def pc(a,b,p):
    return sc(a,p) | (sc(b,p) << (3 if p==2 else 2))

def tors(s,t):
    return [(s*t,s),(-s,-s*(t-s)),(-t,s-t)]

def local(s,t,p):
    # All entries come from actual Q_p points. Stop only at the known
    # dimension of E(Q_p)/2E(Q_p); use None for an incomplete sample.
    goal=8 if p==2 else 4
    span={0}
    def add(c):
        if c not in span:
            span.update([h^c for h in span])
    for a,b in tors(s,t):
        add(pc(a,b,p))
    if len(span)<goal:
        units=[j for j in range(1,9 if p==2 else p) if j%p]
        for k in range(0,12):
            if len(span)==goal: break
            for r in (0,-s,-t):
                if len(span)==goal: break
                for j in units:
                    x=r+j*p**k
                    z=x*(x+s)*(x+t)
                    if z and sc(z,p)==0:
                        add(pc(x,x+s,p))
                        if len(span)==goal: break
    return span if len(span)==goal else None

def rankrows(rows):
    piv={}
    for n in rows:
        while n:
            k=n.bit_length()-1
            if k not in piv:
                piv[k]=n
                break
            n^=piv[k]
    return len(piv)

@lru_cache(None)
def descent(s,t):
    assert 0<s<t
    A=set(primes(s*t))
    B=set(primes(s*(t-s)))
    basis=[(-1,-1)]+[(p,1) for p in sorted(A)]+[(1,p) for p in sorted(B)]
    rows=[]
    for p in sorted(A|B|{2}):
        loc=local(s,t,p)
        if loc is None: continue   # omitting a place only enlarges the bound
        codes=[pc(a,b,p) for a,b in basis]
        for h in range(1,64 if p==2 else 16):
            if all((c&h).bit_count()%2==0 for c in loc):
                rows.append(sum(((c&h).bit_count()%2)<<j for j,c in enumerate(codes)))
    return len(basis)-rankrows(rows)-2

@lru_cache(None)
def tors_bound(s,t):
    g=0
    for p in primerange(5,100):
        p=int(p)
        if s*t*(t-s)%p==0: continue
        sq=residues(p)
        n=1
        for x in range(p):
            z=x*(x+s)*(x+t)%p
            n+=1 if z==0 else 2*(z in sq)
        g=gcd(g,n)
        if g==4: break
    return g

def mask(I):
    return sum(1<<j for j in I)
def subwindow_bounds(N=54):
    H=[j for j in range(52) if isqrt(1+24*j)**2==1+24*j]
    return [(n,sum(i<n for i in H)) for n in range(6,min(N,52)+1)
            if n==min(N,52) or n in H]

def build(N):
    from collections import Counter
    rules=set()
    stats=Counter()
    for b in range(1,N):
        for c in range(b+1,N-b):
            k=gcd(b,c)
            s,t=(b//k)**2,(c//k)**2
            if tors_bound(s,t)==8 and descent(s,t)==0:
                pat=(0,b,c,b+c)
                # With q>0 and the first hit positive, u>bc.
                # All 8 torsion points have x in {0,-s,-t,bc/k^2,-bc/k^2} or infinity.
                for i in range(N-b-c):
                    rules.add(mask(j+i for j in pat))
                stats['quartet shapes before translations']+=1
    for a,b,c in combinations(range(1,N),3):
        if (a-c)%2 or (b-c)%2: continue
        g=gcd(a,gcd(b,c))
        A,B,C=a//g,b//g,c//g
        s,t=C*C-B*B,C*C-A*A
        if tors_bound(s,t)!=4 or descent(s,t)!=0: continue
        pat=tuple((c+e)//2 for e in (-c,-b,-a,a,b,c))
        for i in range(N-c):
            rules.add(mask(j+i for j in pat))
        stats['sextuple shapes before translations']+=1
    return rules,stats
'''
(w/'ell.py').write_text(src)
import sys,time,json
sys.path.insert(0,str(w.resolve()))
from ell import build,subwindow_bounds,descent
t=time.monotonic()
rules,stats=build(54)
(w/'rules.json').write_text(json.dumps(sorted(rules)))
print("rank upper bound for {0,1,52,53}:",descent(1,2704))
print("N=54 certified impossibility masks by size:",
      {k:sum(r.bit_count()==k for r in rules) for k in (4,6)}, dict(stats))
print("published numerical window bounds used:",subwindow_bounds())
print("seconds",round(time.monotonic()-t,2))
```
