```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
import sympy as sp

# Stress-test the same triple certificate on primorial squareclasses.
# For d = 29# or larger, even v=1 exceeds the logged 10^9 step cutoff.
def insert(D, x):
    while x:
        k = x.bit_length()-1
        if k not in D:
            D[k] = x
            return
        x ^= D[k]

@lru_cache(maxsize=300000)
def loc(z,p):
    assert z
    parity = 0
    while z % p == 0:
        z //= p
        parity ^= 1
    if p == 2:
        return parity | {1:0,3:6,5:4,7:2}[z%8]
    return parity | (2 if pow(z%p,(p-1)//2,p) != 1 else 0)

def image(A,B,p):
    w = 3 if p==2 else 2
    D = {}
    def sample(z,den):
        fs = [z,z+A*den**2,z+B*den**2]
        if 0 in fs:
            i = fs.index(0)
            fs[i] = fs[(i+1)%3]*fs[(i+2)%3]
        a,b,c = (loc(k,p) for k in fs)
        if a^b^c == 0:
            insert(D,a|(b<<w))
    for root in (0,-A,-B):
        sample(root,1)
    for den in (1,p):
        for j in range(15):
            for root in (0,-A,-B):
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    if len(D)==w:
                        return tuple(D.values())
                    sample(root*den**2+u*p**j,den)
    assert len(D)==w,(A,B,p)
    return tuple(D.values())

@lru_cache(None)
def chars(w,L):
    D = {}
    for c in range(1,1<<(2*w)):
        if all((c&b).bit_count()%2==0 for b in L):
            insert(D,c)
    return tuple(D.values())

@lru_cache(maxsize=80000)
def equations(G,p,w,L):
    col = [loc(z,p) for z in G]
    col += [z<<w for z in col]
    return tuple(sum(((c&z).bit_count()%2)<<i for i,z in enumerate(col))
                 for c in chars(w,L))

@lru_cache(None)
def factors(n):
    return frozenset(map(int,sp.factorint(n)))

def rank_upper(d,h,t):
    S = sorted(factors(2*d)|factors(h)|factors(t)|factors(t-h))
    G = (-1,*S)
    m = len(G)
    D = {}
    insert(D,1|(1<<m))
    for p in S:
        w = 3 if p==2 else 2
        for eq in equations(G,p,w,image(d*h,d*t,p)):
            insert(D,eq)
    b = 2*m-len(D)-2
    assert b>=0
    return b

def sq(z):
    z=F(z)
    if z<0:
        return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None

Z=sp.symbols('Z')
@lru_cache(None)
def three_x(h,t):
    f=sp.Poly(3*Z**4+4*(h+t)*Z**3+6*h*t*Z**2-(h*t)**2,Z)
    return tuple(F(int(z.p),int(z.q)) for z in f.ground_roots())

def projection(d,h,t):
    # For squarefree d>56, dh is not square. None of the three nonidentity
    # 2-torsion points is twice a rational point (use the root differences).
    # With full 2-torsion, Mazur then gives exponent 2 or 6 in rank zero.
    # Three square factors put the point in 2E(Q), so a finite point must
    # have order 3. The 3-division polynomial scales by X=d*Z.
    assert d>56 and sq(d*h) is None
    return {d*z for z in three_x(h,t)
            if all(sq(d*(z+i)) is not None for i in (0,h,t))}

def hits(a,q):
    return tuple(i for i in range(57) if a+q*i>=0 and isqrt(a+q*i)**2==a+q*i)

def mask_peak(solved):
    forbid=[[0]*57 for _ in range(57)]
    for h,t in solved:
        for i in range(57-t):
            forbid[i][i+h] |= 1<<(i+t)
    peak=count=0
    example=()
    def visit(I,available):
        nonlocal peak,count,example
        n=len(I)
        if n>peak:
            peak,count,example=n,0,I
        if n==peak:
            count+=57-I[-1]
        while peak<13 and available and n+available.bit_count()>=peak:
            b=available&-available
            j=b.bit_length()-1
            available^=b
            nxt=available
            for i in I:
                nxt &= ~forbid[i][j]
            if n+1+nxt.bit_count()>=peak:
                visit(I+(j,),nxt)
    visit((0,),(1<<57)-2)
    assert all((s-r,t-r) not in solved for r,s,t in combinations(example,3))
    return peak,count,example

blocks=[(0,)+tail for tail in combinations(range(1,19),4)]
blocks=[I for I in blocks if I!=(0,1,3,7,8) and not any(
    b-a==c-b==e-c for a,b,c,e in combinations(I,4))]
assert len(blocks)==2928
for pmax in (29,19,23,31,37):
    d=prod(map(int,sp.primerange(2,pmax+1)))
    solved={}
    hist=Counter()
    windows=set()
    for t in range(2,57):
        for h in range(1,t):
            b=rank_upper(d,h,t)
            hist[b]+=1
            if b==0:
                solved[h,t]=projection(d,h,t)
                for x in solved[h,t]:
                    c=sq(x)
                    q=d*c.denominator**2
                    for left in range(57-t):
                        windows.add((c.numerator**2-left*q,q))
    assert sum(hist.values())==1540
    bs=Counter()
    for I in blocks:
        lists=[{x-d*r for x in solved[s-r,t-r]} for r,s,t in combinations(I,3)
               if (s-r,t-r) in solved]
        if not lists:
            bs["open"]+=1
        elif any(all(sq(u+d*i) is not None for i in I) for u in set.intersection(*lists)):
            bs["exhausted, realized"]+=1
        else:
            bs["exhausted, impossible"]+=1
    finite=0
    for a,q in sorted(windows):
        H=hits(a,q)
        finite=max(finite,len(H))
        if len(H)>=13:
            print("COUNTEREXAMPLE",(57,q,a),H,[isqrt(a+q*i) for i in H],flush=True)
            raise SystemExit
    peak,count,I=mask_peak(solved)
    print("primorial",pmax,"d",d,"bounds",sorted(hist.items()),"blocks",dict(bs),
          "finite windows and max",(len(windows),finite),flush=True)
    if peak==13:
        print("unresolved 13-mask, not a progression",I,flush=True)
    else:
        print("avoider peak",peak,"multiplicity",count,"example",I,
              "unconditional upper for this squareclass",max(peak,finite),flush=True)
```
