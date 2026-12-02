```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from time import monotonic
from sympy import Poly, factorint, primerange, symbols

# Locate the next boundary of the genus-two exclusion: four equal-sum
# pairs, rather than five. Do not equate an eight-hit base with a win.
start = monotonic()
def insert(B,v):
    while v:
        i=v.bit_length()-1
        if i not in B:
            B[i]=v
            return
        v^=B[i]

@lru_cache(maxsize=180000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    k=0
    while v%p==0:
        k^=1
        v//=p
    if p==2: return k|((((v-1)//2)&1)<<1)|((((v*v-1)//8)&1)<<2)
    return k|(int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1)^(u*(b>>2))^(v*(a>>2))
    return (u*v*((p-1)//2)^u*(b>>1)^v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

@lru_cache(None)
def squarepart(n):
    return prod(int(p)**(int(v)//2) for p,v in factorint(n).items())

def normalize(e):
    r=min(e)
    h=squarepart(gcd(*(t-r for t in e)))
    return tuple(sorted((t-r)//(h*h) for t in e)),r,h

@lru_cache(None)
def bound(e):
    n=len(e)-1
    ds=[b-a for a,b in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in ds)))
    G,rows=[-1]+S,{}
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        goal=n*L//2
        B={}
        def take(b):
            tail=0
            for v in b: tail^=v
            assert not tail
            insert(B,sum(v<<(i*L) for i,v in enumerate(b[:-1])))
        for t in e:
            a=[t-r for r in e]
            a[a.index(0)]=prod(v for v in a if v)
            take(tuple(loc(v,p) for v in a))
        if p and len(B)<goal:
            levels=set(range(-3,4))
            for d in ds:
                k=0
                while d%p==0: k,d=k+1,d//p
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(B)==goal: break
                den,step=p**max(-k,0),p**max(k,0)
                c=loc(den,p)
                for t in e:
                    if len(B)==goal: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(t-r)+u*step for r in e]
                        if 0 in a: continue
                        b=[loc(v,p)^c for v in a]
                        f=0
                        for v in b: f^=v
                        if not f: take(b)
                        if len(B)==goal: break
        assert len(B)<=goal
        table=[sum(hil(loc(g,p),s,p)<<j for j,g in enumerate(G)) for s in range(1<<L)]
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(n)]
            f=0
            for v in b: f^=v
            insert(rows,sum(table[v^f]<<(j*len(G)) for j,v in enumerate(b)))
    ans=n*len(G)-len(rows)-n
    assert ans>=0
    return ans

def sqrtq(q):
    q=F(q)
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X=symbols('X')
def ratroots(f):
    return {F(int(t.p),int(t.q)) for t in Poly(f,X,domain="QQ").ground_roots()}

@lru_cache(None)
def torsion_x(e):
    f=lambda x:prod(x-r for r in e)
    d=0
    for p in primerange(3,80):
        if len({r%p for r in e})<3: continue
        sq={i*i%p for i in range(1,p)}
        n=1+sum(1 if not f(i)%p else 2*int(f(i)%p in sq) for i in range(p))
        d=gcd(d,n)
        if d==4: return set(map(F,e))
    a,b,c=-sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    N=X**4-2*b*X**2-8*c*X+b*b-4*a*c
    D=4*(X**3+a*X**2+b*X+c)
    layer=set(map(F,e))|{x for x in ratroots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
                           if sqrtq(f(x)) is not None}
    out=set(layer)
    for _ in range(2):
        halves={x for t in layer for x in ratroots(N-t*D) if f(x) and sqrtq(f(x)) is not None}
        layer=halves-out
        out|=halves
    return out

@lru_cache(None)
def finite_x(s):
    # All selected X-s_i must be nonzero squares. Three linear factors
    # give a cubic; four give an elliptic quotient in a branch chart.
    if len(s)==3:
        e,r,h=normalize(s)
        if bound(e): return None
        cs={h*h*v+r for v in torsion_x(e)}
    else:
        z=s[0]
        K=prod(z-t for t in s[1:])
        raw=tuple(-K//(z-t) for t in s[1:])
        e,r,h=normalize(raw)
        if bound(e): return None
        cs={z+F(K,h*h*v+r) for v in torsion_x(e) if h*h*v+r}
    return tuple(sorted(x for x in cs if x>max(s) and all(sqrtq(x-t) is not None for t in s)))

def quintic_zero(e):
    # Trivial split Kummer class => [P-infinity] belongs to 2J(Q).
    # If rank zero and |J(Q)| divides 32, full rational J[2] implies
    # 2J(Q) is contained in J[2]. Only branches or infinity can qualify.
    d=0
    for p in primerange(5,100):
        R={v%p for v in e}
        if len(R)!=5: continue
        sq={i*i%p for i in range(p)}
        allowed={u for u in range(p) if all((u-r)%p in sq for r in R)}
        if allowed<=R: return ("known disks",p)
        ch=[0]+[1 if x in sq else -1 for x in range(1,p)]
        w=ch.index(-1)
        n1=p+1+sum(ch[prod(u-r for r in R)%p] for u in range(p))
        n2=p*p+1+sum(ch[prod((a-r)**2-w*b*b for r in R)%p]
                      for a in range(p) for b in range(p))
        d=gcd(d,(n1*n1+n2)//2-p)
        if d in (16,32): return ("torsion divisor",d,p)
    return None

bench=tuple(n for n in range(57) if sqrtq(1+24*n) is not None)
def test(D,cs):
    S=tuple(sorted((D[-1]+sg*d)//2 for d in D for sg in (-1,1)))
    out=[]
    for x in cs:
        z=sqrtq(x)
        if z is None: continue
        for t in ((z-D[-1])/2,(-z-D[-1])/2):
            if not t or not all((t+i)/t>0 and sqrtq((t+i)/t) is not None for i in S): continue
            best=(0,None)
            for b in range(57-D[-1]):
                q=1/t
                a=1-b*q
                hits=tuple(n for n in range(57) if sqrtq(a+n*q) is not None)
                H=lcm(q.denominator,a.denominator)
                prog=(57,int(q*H*H),int(a*H*H),hits)
                if len(hits)>best[0]: best=len(hits),prog
            out.append((D,str(t),best))
    return out

stages=Counter()
pool=[]
actual=[]
for odd in (0,1):
    for D in combinations(range(2-odd,57,2),4):
        stages[odd,"all"]+=1
        S=tuple(sorted((D[-1]+sg*d)//2 for d in D for sg in (-1,1)))
        if any(S[j+k-1]-S[j]<w for k,w in ((4,4),(5,7),(6,12),(7,15),(8,22))
               for j in range(9-k)): continue
        m=sum(1<<i for i in S)
        if any(m&(m>>h)&(m>>(2*h))&(m>>(3*h)) for h in range(1,D[-1]//3+1)): continue
        stages[odd,"short"]+=1
        A=(0,)+tuple(d*d for d in D)
        cs=None
        for s in combinations(A,3):
            cs=finite_x(s)
            if cs is not None: break
        if cs is not None:
            actual.extend(test(D,cs))
            stages[odd,"cubic list"]+=1
            continue
        pool.append((odd,D,A))
print("four-pair raw census after short constraints and projected cubics",stages,
      "remaining",len(pool),"elapsed",round(monotonic()-start,1),flush=True)

# The other quotient for centered sextets uses the four factors including
# X. Test it first; postpone the generic quartic until the genus-two pass.
left=[]
for odd,D,A in pool:
    cs=None
    for s in combinations(A[1:],3):
        cs=finite_x((0,)+s)
        if cs is not None: break
    if cs is not None:
        actual.extend(test(D,cs))
        stages[odd,"other centered quotient"]+=1
    else: left.append((odd,D,A))
print("after both centered quotients",len(left),"elapsed",round(monotonic()-start,1),flush=True)

hist=Counter()
unresolved=[]
cache={}
for odd,D,A in left:
    if monotonic()-start>252:
        unresolved.append((odd,D,A))
        continue
    e,r,h=normalize(A)
    if e not in cache:
        ub=bound(e)
        cache[e]=(ub,quintic_zero(e) if ub==0 else None)
    ub,cert=cache[e]
    hist[ub]+=1
    if cert is None:
        unresolved.append((odd,D,A))
    else:
        stages[odd,"projected genus two"]+=1
print("census by stage",sorted(stages.items()),"quintic rank bounds by base",sorted(hist.items()),
      "unresolved",len(unresolved),"rank-tested unique quintics",len(cache),flush=True)
print("actual eight-hit bases with complete extensions",actual[:8],"total slopes",len(actual),
      "wins",[v for v in actual if v[2][0]>len(bench)])
print("first unresolved quadruples of index differences",[D for _,D,A in unresolved[:10]])
```
