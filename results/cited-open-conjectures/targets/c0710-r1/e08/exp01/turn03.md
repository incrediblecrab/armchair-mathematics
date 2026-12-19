```python
from pathlib import Path
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt
from time import monotonic
import numpy as np
from sympy import factorint, Poly, symbols, QQ

start = monotonic()
previous = Path("n57_mod5_join_survivors.npz")

def mask(I):
    return sum(1 << i for i in I)

def rebuild(t):
    bounds = [(4,3),(7,4),(12,5),(15,6),(22,7),(26,8),(35,9),(40,10),(51,11),(52,12)]
    def windows(n):
        return {(mask(range(j,min(n,j+L*d),d)),c) for L,c in bounds
                for d in range(1,(n-1)//c+1) for j in range(n-c*d)}
    def block(indices):
        ws = windows(len(indices))
        return [mask(indices[i] for i in s) for s in combinations(range(len(indices)),5)
                if all((mask(s)&w).bit_count()<=c for w,c in ws)]
    u,v = (tuple(range((t+k)%5,57,5)) for k in (-1,1))
    A,B = block(u),block(v)
    U,V,T = mask(u),mask(v),mask((t,t+25,t+50))
    allB = (1<<len(B))-1
    rows = [allB]*len(A)
    @lru_cache(None)
    def atleast(w,k):
        if k<=0: return allB
        if k>min(5,w.bit_count()): return 0
        return sum(1<<j for j,b in enumerate(B) if (b&w).bit_count()>=k)
    for w,c in windows(57):
        x,y,k = U&w,V&w,c+1-(T&w).bit_count()
        if min(5,x.bit_count())+min(5,y.bit_count())<k: continue
        bad = [atleast(y,k-i) for i in range(6)]
        for i,a in enumerate(A):
            rows[i] &= ~bad[(a&x).bit_count()]
    @lru_cache(None)
    def containing(x):
        return tuple(i for i,a in enumerate(A) if a&x==x)
    def forbid(m):
        if m&~(U|V|T): return
        x,y = m&U,m&V
        keep = ~atleast(y,y.bit_count())
        if keep!=-1:
            for i in containing(x): rows[i] &= keep
    for s,hs in [((0,3,8,14,19,22),(1,2)),((0,1,3,7,8),(1,))]:
        for h in hs:
            for j in range(57-h*s[-1]):
                forbid(mask(j+h*i for i in s))
                forbid(mask(j+h*(s[-1]-i) for i in s))
    pairs = {}
    for i,j in combinations([i for i in range(57) if (U|V|T)>>i&1],2):
        pairs.setdefault(i+j,[]).append((j-i,(1<<i)|(1<<j)))
    exc = {(8,26,28,30),(14,38,40,52),(19,33,37,39)}
    for g in pairs.values():
        for quad in combinations(g,4):
            if tuple(sorted(d for d,_ in quad)) not in exc:
                forbid(sum(m for _,m in quad))
    result = []
    for a,r in zip(A,rows):
        while r:
            bit = r&-r
            result.append(T|a|B[bit.bit_length()-1])
            r -= bit
    return np.array(result,dtype=np.uint64)

if previous.is_file():
    with np.load(previous) as z:
        parts = [z[f"t{t}"] for t in range(7)]
else:
    parts = [rebuild(t) for t in range(7)]
    np.savez_compressed(previous,**{f"t{i}":p for i,p in enumerate(parts)})
assert list(map(len,parts)) == [26787,32948,32948,7624,32948,32948,26787]
print("Recovered starting masks:",sum(map(len,parts)),flush=True)

# Execute the helper directly rather than relying on the runner's import path.
helper = Path("n57_elliptic_sieve.py")
if not helper.is_file():
    helper.write_text(r'''
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
from sympy import factorint, Poly, symbols, QQ

def sq(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

@lru_cache(None)
def primes(n): return tuple(map(int,factorint(abs(n))))

@lru_cache(None)
def charts(m,p):
    return set(i*i%m for i in range(m)), set(i*i%m for i in range(0,m,p))

def local(d,A,b,p):
    if p<=7:
        m={2:512,3:81,5:125,7:49}[p]
        squares,other=charts(m,p)
        return (any(((d*h+A)*h+b)%m in squares for h in squares)
                or any(((b*h+A)*h+d)%m in squares for h in other))
    qr,_=charts(p,p)
    for c,e,hs in ((d,b,range(p)),(b,d,(0,))):
        for h in hs:
            z=h*h
            f=(c*z+A)*z+e
            r=f%p
            if (r and r in qr) or (not r and ((2*h*(2*c*z+A))%p or f%(p*p)==0)):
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
    ps=tuple(sorted({2,*primes(D),*primes(E),*primes(E-D)}))
    for e,f,g in ((0,D,E),(E,0,D),(D,0,E)):
        A,B=2*e-f-g,(e-f)*(e-g)
        sides=sorted(((A,B),(-2*A,A*A-4*B)),key=lambda ab:len(divclasses(ab[1])))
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
    D,E=(b-a)*c,b*(c-a)
    x0=b*c
    if not maybe_torsion(x0,D,E) or not rankzero(D,E): return None
    out=[]
    for x in torsion_x(D,E):
        r=F(x-x0,a*b*c)
        if r and all(sq(1+h*r) for h in (a,b,c)): out.append(r)
    assert F(x0) in torsion_x(D,E)
    return tuple(out)
''')
exec(compile(helper.read_text(),str(helper),"exec"),globals())
assert slopes(1,2,3)==()
benchmark = tuple(i for i in range(57) if sq(1+24*i))
assert len(benchmark)==12

def bitmap(bs):
    return int.from_bytes(np.packbits(bs,bitorder="little").tobytes(),"little")

def sieve(parts,stride5):
    ms=np.concatenate(parts)
    ix=[bitmap((ms & np.uint64(1<<i))!=0) for i in range(57)]
    kill=0
    nanchors=finite_anchors=maxhits=0
    shapes=set()
    for c in range(3,12 if stride5 else 57):
        for a,b in combinations(range(1,c),2):
            if gcd(gcd(a,b),c)!=1: continue
            rs=slopes(a,b,c)
            if rs is None: continue
            for h in range(1,56//c+1):
                if (h%5==0)!=stride5: continue
                for j in range(57-h*c):
                    m=ix[j]&ix[j+h*a]&ix[j+h*b]&ix[j+h*c]
                    if not m: continue
                    shapes.add((a,b,c))
                    nanchors+=1
                    for R in rs:
                        r=R/h
                        if r<0: continue
                        finite_anchors+=1
                        hits=tuple(i for i in range(57) if sq(1+(i-j)*r))
                        maxhits=max(maxhits,len(hits))
                        if len(hits)>len(benchmark):
                            # Smallest positive square at j that clears the step denominator.
                            den=r.denominator
                            k=int(np.prod([],dtype=int)) if den==1 else 1
                            for p,e in factorint(den).items():
                                if e%2: k*=int(p)
                            q=k*r.numerator
                            A=k*den-j*q
                            cert=tuple((i,isqrt(A+i*q)) for i in hits)
                            assert all(x*x==A+i*q for i,x in cert)
                            print("EXACT WIN",57,q,A,cert,"benchmark",benchmark,flush=True)
                            raise SystemExit
                    kill|=m
    out=[]
    for p in parts:
        n=len(p)
        buf=(kill&((1<<n)-1)).to_bytes((n+7)//8,"little")
        bad=np.unpackbits(np.frombuffer(buf,dtype=np.uint8),bitorder="little")[:n]
        out.append(p[bad==0])
        kill >>= n
    print("stride-5 quartets" if stride5 else "remaining quartets",
          "rank-zero shapes present",len(shapes),"placed rank-zero quartets",nanchors,
          "positive finite slopes at placements",finite_anchors,
          "max hits" if finite_anchors else "no positive slope; max not applicable",
          maxhits if finite_anchors else None,
          "remaining by t",list(map(len,out)),"total",sum(map(len,out)),
          "seconds",round(monotonic()-start,1),flush=True)
    return out

parts=sieve(parts,True)
parts=sieve(parts,False)
np.savez_compressed("n57_mod5_quartet_survivors.npz",**{f"t{i}":p for i,p in enumerate(parts)})
for t,p in enumerate(parts):
    if len(p):
        print("first remaining",t,[i for i in range(57) if int(p[0])>>i&1])
```
