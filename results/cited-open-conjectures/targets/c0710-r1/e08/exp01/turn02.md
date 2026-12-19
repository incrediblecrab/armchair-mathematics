```python
from pathlib import Path
src = r'''
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
from sympy import factorint, Poly, symbols, QQ

def sq(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(abs(n))))

@lru_cache(None)
def charts(m,p):
    return (set(i*i%m for i in range(m)),
            tuple(set(i*i%m for i in range(0,m,p))))

def local(d,A,b,p):
    # N^2 = d*u^4 + A*u^2*v^2 + b*v^4, (u,v) primitive.
    if p<=7:
        m={2:512,3:81,5:125,7:49}[p]
        squares,other=charts(m,p)
        return (any(((d*h+A)*h+b)%m in squares for h in squares)
                or any(((b*h+A)*h+d)%m in squares for h in other))
    # Mod p^2: at a simple zero mod p there is a lift to zero.
    qr,_=charts(p,p)
    for c,e,hs in ((d,b,range(p)),(b,d,(0,))):
        for h in hs:
            z=h*h
            f=(c*z+A)*z+e
            r=f%p
            if r:
                if r in qr: return True
            elif (2*h*(2*c*z+A))%p or f%(p*p)==0:
                return True
    return False

@lru_cache(None)
def divclasses(B):
    ds=[1]
    for p in primes(B): ds += [p*k for k in ds]
    return tuple(ds+[-k for k in ds])

def nsel(A,B,ps,limit):
    n=0
    for d in divclasses(B):
        b=B//d
        if d<0 and b<0 and (A<=0 or A*A<4*B): continue
        if all(local(d,A,b,p) for p in ps):
            n+=1
            if n>limit: return n
    return n

@lru_cache(None)
def rankzero(D,E):
    assert 0<D<E
    ps=tuple(sorted({2,*primes(D),*primes(E),*primes(E-D)}))
    # Each rational 2-isogeny gives 2^rank = |im alpha|*|im alpha'|/4.
    for e,f,g in ((0,D,E),(E,0,D),(D,0,E)):
        A,B=2*e-f-g,(e-f)*(e-g)
        C=A*A-4*B
        sides=sorted(((A,B),(-2*A,C)),key=lambda ab:len(divclasses(ab[1])))
        s=nsel(*sides[0],ps,4)
        if s<=4:
            t=nsel(*sides[1],ps,4//s)
            assert s*t>=4
            if s*t==4: return True
    return False

def psi3(x,D,E):
    A,B=-D-E,D*E
    return ((3*x+4*A)*x+6*B)*x*x-B*B

def double_x(x,D,E):
    return F((x*x-D*E)**2,4*x*(x-D)*(x-E))

def maybe_torsion(x,D,E):
    # Full rational 2-torsion: Mazur allows exponent only 2,4,6,8.
    es=(0,D,E)
    if x in es: return True
    z=double_x(x,D,E)
    return z in es or psi3(z,D,E)==0 or double_x(z,D,E) in es

@lru_cache(None)
def torsion_x(D,E):
    es=(0,D,E)
    xs=set(map(F,es))
    front=xs.copy()
    for _ in range(2):
        new=set()
        for x in front:
            dif=[x-e for e in es]
            if not all(map(sq,dif)): continue
            rs=[F(isqrt(y.numerator),isqrt(y.denominator)) for y in dif]
            for i,j,k in product((1,-1),repeat=3):
                a,b,c=i*rs[0],j*rs[1],k*rs[2]
                new.add(x+a*b+b*c+c*a)
        front=new-xs
        xs |= new
    X=symbols('X')
    for rt in Poly(psi3(X,D,E),X,domain=QQ).ground_roots():
        x=F(int(rt.p),int(rt.q))
        if sq(x*(x-D)*(x-E)):
            xs.add(x)
            for e in es:
                f,g=(z for z in es if z!=e)
                xs.add(e+F((e-f)*(e-g),x-e))
    return tuple(sorted(xs))

@lru_cache(None)
def slopes(a,b,c):
    # Divide all quartet terms by its first square. The three remaining
    # square conditions are 1+a*r,1+b*r,1+c*r with r=q/(first square).
    D,E=sorted(((b-a)*c,b*(c-a)))
    x0=b*c
    if not maybe_torsion(x0,D,E) or not rankzero(D,E): return None
    out=[]
    for x in torsion_x(D,E):
        r=F(x-x0,a*b*c)
        if r and all(sq(1+h*r) for h in (a,b,c)): out.append(r)
    assert F(x0) in torsion_x(D,E)
    return tuple(out)
'''
Path('n57_elliptic_sieve.py').write_text(src)
from n57_elliptic_sieve import *
from itertools import combinations
from collections import Counter
import numpy as np

assert slopes(1,2,3)==()
Z=np.load('n57_mod5_join_survivors.npz')
parts=[Z[f't{i}'] for i in range(7)]
ms=np.concatenate(parts)
def bitmap(bs):
    return int.from_bytes(np.packbits(bs,bitorder='little').tobytes(),'little')
ix=[bitmap((ms & np.uint64(1<<i))!=0) for i in range(57)]
live=(1<<len(ms))-1
def counts(m):
    ans=[]
    for p in parts:
        ans.append((m&((1<<len(p))-1)).bit_count())
        m >>= len(p)
    return ans
def present(ii):
    m=live
    for i in ii:
        m &= ix[i]
        if not m: break
    return m

# First handle quartets inside either compressed five-hit block, then
# other quartets. A rank-zero quartet fixes finitely many slopes; check
# every such slope on the ORIGINAL window, not only on the quartet.
from time import monotonic
start=monotonic()
for stage in ('stride5','other'):
    stat=Counter(); maxhits=0; kills=0
    for c in range(3,57):
        for a,b in combinations(range(1,c),2):
            if gcd(gcd(a,b),c)!=1: continue
            for h in range(1,57//c+1):
                if h*c>56 or (h%5==0)!=(stage=='stride5'): continue
                anchors=[]
                for j in range(57-h*c):
                    m=present((j,j+h*a,j+h*b,j+h*c))
                    if m: anchors.append((j,m))
                if not anchors: continue
                stat['tested gap triples']+=1
                rs=slopes(a,b,c)
                if rs is None: continue
                stat['rank-zero gap triples']+=1
                if rs: stat['with nonconstant slope']+=1
                for j,m in anchors:
                    for R in rs:
                        r=R/h
                        if r<0: continue  # Reverse to make q positive.
                        hits=tuple(i for i in range(57) if sq(1+(i-j)*r))
                        maxhits=max(maxhits,len(hits))
                        if len(hits)>=13:
                            q=r.numerator*r.denominator
                            A=r.denominator**2-j*q
                            print('EXACT WIN',A,q,hits,flush=True)
                            raise SystemExit
                    kills |= m
    live &= ~kills
    print(stage,dict(stat),'largest finite-slope window',maxhits,
          'survivors by t',counts(live),'total',live.bit_count(),
          'seconds',round(monotonic()-start,1),flush=True)

keep=np.unpackbits(np.frombuffer(live.to_bytes((len(ms)+7)//8,'little'),dtype=np.uint8),
                   bitorder='little')[:len(ms)].astype(bool)
parts2=np.split(ms[keep],np.cumsum(counts(live))[:-1])
np.savez_compressed('n57_mod5_quartet_survivors.npz',**{f't{i}':p for i,p in enumerate(parts2)})
```
