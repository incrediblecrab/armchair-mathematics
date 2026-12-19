```python
# Independent coverage audit: solve one Boolean problem on all 54 positions,
# without forcing any anchor or using Q(53) or the N=52 equality classification.
import base64, zlib, hashlib, time
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from fractions import Fraction as F
from collections import Counter
from sympy import factorint, primerange

def sq(z): return z>=0 and isqrt(z)**2==z
def score(a,q,N=54): return tuple(i for i in range(N) if sq(a+i*q))

# Show explicitly that the positive-rank anchor curve does yield actual
# four-square progressions. Only an exact 13-hit score would be a winner.
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    h=(3*x*x+5410*x+2704)/(2*y) if P==Q else (w-y)/(z-x)
    u=h*h-2705-x-z
    return u,h*(x-u)-y
def ap(P):
    u,v=P
    t=(u-52)/2756
    if not t: return None
    ds=[1+s*t for s in (0,1,52,53)]
    assert all(sq(z.numerator) and sq(z.denominator) for z in ds)
    d=lcm(*(isqrt(z.denominator) for z in ds))
    a=d*d; q=a*t
    assert q.denominator==1
    q=int(q)
    if q<0: a,q=a+53*q,-q
    return a,q
P0=(F(52),F(2756))
points=[(F(-4),F(180)),(F(-2500),F(35700))]
AP=set()
for P in points:
    step=add(P,P)
    for sign in (-1,1):
        U=P0
        for n in range(1,4):
            U=add(U,(step[0],sign*step[1]))
            if U is not None and (A:=ap(U)): AP.add(A)
a,q=min(AP,key=lambda A:max(A))
print("smallest constructed four-anchor witness (a,q), indices, square roots:",
      (a,q),score(a,q),[isqrt(a+i*q) for i in score(a,q)],flush=True)

# Decode all 68 reusable exclusion certificates from turn 7.
blob='c-nPUOM>e#2;288Uc|=O&iya;kbuN)=WS-1@DoCiT3Rcu7p+C@hn9AgdKbY@`_(?x{**S-p_Mw_q0iFo!5n63_TqwzWilh}Q%YT>N@S4CkRDp5nj15iG0o;Z9t6F>+RF+nB70a7MSNDdn^R+b$0x9fHK1l!0A%^*kPt3(V7&QThHr<?Qixw@@35PdJOx3cq&@Hv+6?se-_rN5^vb#*r;(g+c=;cd0Kwk+Uw<e>e(EzoRzSC9IvhYSpeUhVC2WGq3d#<38=yEvQkI9?Ow8r6Hv+gp&Gq3+Q;4js$La``06qUW7>sxyP+Qrbm#=QNLQW9+_wY#ykQhHhpn`{RaD1T<dp(0<j^P0SI;^h?C76N|@jU=N`al#y1cURKq5z{%`plpK;2A=y!1VFCBm377siKPz@pN$_*+WNsyNIn{zD3p7L?Q*-tZ3iReQ1`M9)kp+3!Ts!8~{PGiVFb_4Xe^Ab*mcj?<OlJLLy~z@KMC3LL)$M;bk~%1(fKqtf}NZgSr-mCD6_M#@nCeyU>f=r@eZ9)aJHHKRR%Z#J7zA-wuuhR|$Ko2ZhN{u8ME^8E&(%;ahlW<RviLAI2}_imf`}MSCoS2J1G$m*GwVv5eTHegXu6_Jk3n+J8I(gsY(CJ{~C=wgDxK!Tty>*TuyS46ZXvu(p#tOY~4~IPf6ALEfXM&SD&daVVJxv31xR*ZQv#dl_I@C{)orINQm<&0RjFvw_S%T*jL@%PZC*hTzAt-+!EB^v09h=b53Viq#1+GCDsikpKi4X?gTF8E@CZx1bib>sR$j&-Q#xC#l^<7+)-<x!#-o&2Fyh2ld+QsX~4*Mxv|U>Yd|#z6W>EbN>p=>=EDn)5yqyT-49tl<K0xq+P=9@|j-h^A7+Om(u'
raw=zlib.decompress(base64.b85decode(blob))
assert hashlib.sha256(raw).hexdigest()=="c35b78bcfcc08f664c9e17a71c5d507df75dd01d1fd91e0b67cb903964ad266e"
rows=[tuple(map(int,r.split(b","))) for r in raw.splitlines()]
assert len(rows)==68
words="""244120100a08 2280030910800 406411e201820 182c01000 800210000 254027204400 c520402284600 2004d6400400 4008800061000 a400040400000 22102252c0000 428444200000 90080000000 a400100300000 140460000 230000000 880062000000 310284900000 21402000000 b006020800000 1108412000000 152804000000 c42191a000000 61010a8000000 2000030000000 2530440000000 3700aa0000000 420000000000 5000500000000 1142000000000 2e34000000000 c004400000000 220000000000 a2000000000 82000000000 4800000000000 0 600000000000 0 3080000000000 e000000000000 700000000000 8200000000000 0 0 0 2000000000000 0 8000000000000"""
pairs={(b,c) for b,h in enumerate(words.split(),2) for c in range(b+1,52) if int(h,16)>>c&1}
assert len(pairs)==234
def mask(I): return sum(1<<j for j in I)
extras={mask((0,1,b,c,52,53)) for b,c in pairs}
for row in rows:
    S=(0,)+row[:5]
    for I in {S,tuple(S[-1]-s for s in reversed(S))}:
        for k in range(1,53//I[-1]+1):
            m=mask(k*s for s in I)
            for i in range(54-k*I[-1]): extras.add(m<<i)

@lru_cache(None)
def primes(n): return tuple(map(int,factorint(n)))
@lru_cache(None)
def qr(p): return {i*i%p for i in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: n//=p; v^=1
    return v | (({1:0,3:3,5:2,7:1}[n%8] if p==2 else int(n%p not in qr(p)))<<1)
def ins(B,n):
    while n:
        k=n.bit_length()-1
        if k not in B: B[k]=n; return
        n^=B[k]
@lru_cache(None)
def rank0(s,t):
    E=(0,-s,-t)
    basis=[(-1,-1)]+[(p,1) for p in primes(s*t)]+[(1,p) for p in primes(s*(t-s))]
    mat={}
    for p in sorted(set(primes(2*s*t*(t-s)))):
        w=3 if p==2 else 2
        pc=lambda a,b: sc(a,p)|(sc(b,p)<<w)
        B={}
        for a,b in [(s*t,s),(-s,-s*(t-s)),(-t,s-t)]: ins(B,pc(a,b))
        for k in range(12):
            if len(B)==w: break
            for r in E:
                if len(B)==w: break
                for j in range(1,9 if p==2 else p):
                    if j%p==0: continue
                    u=r+j*p**k; z=u*(u+s)*(u+t)
                    if z and sc(z,p)==0:
                        ins(B,pc(u,u+s))
                        if len(B)==w: break
        if len(B)!=w: continue
        rr=[0]*(2*w)
        for j,(a,b) in enumerate(basis):
            n=pc(a,b)
            for k in sorted(B,reverse=True):
                if n>>k&1: n^=B[k]
            for k in range(2*w):
                if n>>k&1: rr[k]|=1<<j
        for r in rr: ins(mat,r)
    return len(basis)-len(mat)==2
@lru_cache(None)
def tors(s,t):
    g=0
    for p in map(int,primerange(5,100)):
        if s*t*(t-s)%p==0: continue
        z=[x*(x+s)*(x+t)%p for x in range(p)]
        n=p+1+sum((1 if a in qr(p) else -1) for a in z if a)
        g=gcd(g,n)
        if g==4: break
    return g
ell=set()
def ban(I):
    m=mask(I)
    for j in range(54-max(I)): ell.add(m<<j)
for b in range(1,54):
    for c in range(b+1,54-b):
        d=gcd(b,c); s,t=(b//d)**2,(c//d)**2
        if tors(s,t) in (8,16) and rank0(s,t): ban((0,b,c,b+c))
for a,b,c in combinations(range(1,54),3):
    if (a-c)%2 or (b-c)%2: continue
    d=gcd(a,gcd(b,c)); A,B,C=a//d,b//d,c//d
    s,t=C*C-B*B,C*C-A*A; T=tors(s,t)
    if T not in (4,8,12,16) or not rank0(s,t): continue
    X=[isqrt(s*t)] if T==16 and sq(s*t) else []
    if T==12:
        f=lambda x:3*x**4+4*(s+t)*x**3+6*s*t*x*x-s*s*t*t
        lo,hi=0,s*t+1
        while hi-lo>1:
            mid=(lo+hi)//2
            if f(mid)<0: lo=mid
            else: hi=mid
        if not f(hi): X=[hi]
    if not any(all(map(sq,(u,u+s,u+t,u+C*C))) for u in X):
        ban(tuple((c+h)//2 for h in (-c,-b,-a,a,b,c)))
print("independently regenerated elliptic counts",Counter(m.bit_count() for m in ell),
      "genus-two translated/dilated/reflected masks",len(extras),flush=True)

from pysat.solvers import Solver
# H(i,k) iff the first i positions contain at least k selected hits.
# Encode its defining recurrence exactly. k=14 permits exact mask size 13.
def H(i,k): return 55+15*i+k
cnf=[]
for i in range(55): cnf.append([H(i,0)])
for k in range(1,15): cnf.append([-H(0,k)])
for i in range(1,55):
    for k in range(1,15):
        u,v,w=H(i,k),H(i-1,k),H(i-1,k-1)
        cnf.extend([[-v,u],[-w,-i,u],[-u,v,w],[-u,v,i]])
bounds=((7,4),(12,5),(15,6),(22,7),(26,8),(35,9),(40,10),(51,11),(52,12))
for length,cap in bounds:
    for s in range(55-length):
        for k in range(1,15-cap):
            cnf.append([-H(s+length,k+cap),H(s,k)])
for m in sorted(ell|extras):
    cnf.append([-(j+1) for j in range(54) if m>>j&1])
t=time.monotonic()
with Solver(name="cadical195",bootstrap_with=cnf) as solver:
    hits=score(1,24)
    fixed=[j+1 if j in hits else -(j+1) for j in range(54)]
    assert solver.solve(assumptions=fixed+[H(54,12),-H(54,13)])
    possible=solver.solve(assumptions=[H(54,13),-H(54,14)])
    print("benchmark positive control: SAT; any unanchored 13-mask:",
          "SAT" if possible else "UNSAT","clauses",len(cnf),
          "seconds",round(time.monotonic()-t,2),flush=True)
    if possible:
        model=set(solver.get_model())
        print("unresolved mask",tuple(i for i in range(54) if i+1 in model))
```
