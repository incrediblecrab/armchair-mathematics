```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Solver
import base64,zlib

start=monotonic()
def sq(n):return n>=0 and isqrt(n)**2==n
@lru_cache(maxsize=180000)
def norm(w):
    g=gcd(*w); w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))
def shape(v):return norm(tuple(x-v[0] for x in v))
def places(s):
    for w in sorted({s,tuple(s[-1]-x for x in s[::-1])}):
        for h in range(1,56//s[-1]+1):
            for j in range(57-h*s[-1]):yield tuple(j+h*x for x in w)
def bm(w):return sum(1<<x for x in w)

# Protect against unnamed bielliptic sextuple exclusions by rejecting an
# unwitnessed sextuple if its branch points have ANY projective symmetry.
@lru_cache(maxsize=180000)
def orbit(w):
    keys=[]
    for a in (w,w[::-1]):
        for i in range(6):
            t=a[i:]+a[:i]; x,y,z=t[:3]
            K=[]
            for j in t[3:]:
                n=(j-y)*(z-x);d=(j-x)*(z-y)
                g=gcd(n,d)*(1 if d>0 else -1)
                K.extend((n//g,d//g))
            keys.append(tuple(K))
    return min(keys),12//len(set(keys))

def infinite(b,c,d,x,y,z):
    p=1009; A=(b*c+b*d+c*d)%p;B=b*c*d*(b+c+d)%p
    inv=pow(z,-1,p)
    P=(x*inv**2%p,y*inv**3%p)
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        t=(m*m-A-x-u)%p
        return t,(m*(x-t)-y)%p
    D=add(P,P); H=add(D,D)
    return add(D,H) is not None and add(H,H) is not None

positive={}; unavailable=set()
for b,c,d in combinations(range(1,57),3):
    s=(0,b,c,d)
    if shape(s)!=s:continue
    if infinite(b,c,d,0,b*c*d,1):
        positive[s]=(0,b*c*d,1);continue
    for z in (1,2,3):
        e,f,g=(-c*d*z*z,-b*d*z*z,-b*c*z*z)
        found=False
        for lo,hi in ((e+1,f),(g+1,20001)):
            for x in range(lo,hi):
                n=(x-e)*(x-f)*(x-g)
                if sq(n) and gcd(x,z)==1 and infinite(b,c,d,x,isqrt(n),z):
                    positive[s]=(x,isqrt(n),z);found=True;break
            if found:break
        if found:break
    else:unavailable.add(s)

P5=int.from_bytes(zlib.decompress(base64.b85decode("c-l>jI}U^}3`Ad|fKqH>Zs39ji9@)c*qRd=v<F{@k6;Sh^YMVLUl;+Ok(j!O;T@LnA~}@Fw4H1gEbvQUv2&xInxu3@;(+Yjuw1-QqTVh~S{4#jcq21F)$p|cJaRqD#q<%*$3L%!3up")),"little")
tab5=[s for t in combinations(range(1,19),4) if (s:=(0,)+t)==shape(s)]
wit5={s for j,s in enumerate(tab5) if P5>>j&1}
assert len(wit5)==90

# Modest direct witness catalogue for sextuples, indexed by primitive shape.
wit6={}
for q in range(1,1801):
    groups=defaultdict(list)
    for r in range(1,q+1):
        if gcd(r,q)==1:groups[r*r%q].append(r)
    for rs in groups.values():
        roots=[r+k*q for k in range(8) for r in rs];j=0
        for i,r in enumerate(roots):
            j=max(i+1,j)
            while j<len(roots) and roots[j]**2-r*r<=56*q:j+=1
            if j-i<6:continue
            w=tuple((x*x-r*r)//q for x in roots[i+1:j])
            for t in combinations(w,5):
                s=shape((0,)+t);h=gcd(*t)
                if s in wit6:continue
                A,Q=(r*r,q*h) if t[-1]//h==s[-1] and tuple(v//h for v in t)==s[1:] else (r*r+q*t[-1],-q*h)
                assert all(A+x*Q>0 and sq(A+x*Q) for x in s)
                wit6[s]=(A,Q)

sources=((0,1,4,5,6,14),(0,1,12,22,51,53))
sourcekeys={orbit(s)[0] for s in sources}
explicit={shape(w) for w in sources+((0,6,13,15,16,18),(0,3,4,10,13),(0,1,3,8,46,51,53,54))}
base=CardEnc.equals(list(range(1,58)),bound=13,top_id=57)
sol=Solver(name="cadical195",bootstrap_with=base.clauses)
sol.add_clause([1]);top=base.nv
def atmost(v,cap,guard=0):
    global top
    if len(v)<=cap:return
    e=CardEnc.atmost(v,bound=cap,top_id=top)
    top=e.nv
    for c in e.clauses:sol.add_clause(([-guard] if guard else [])+c)
for s in sorted(unavailable|explicit):
    for w in places(s):sol.add_clause([-i-1 for i in w])

guard={}
for p in (7,11):
    top+=1;guard[p]=top;used=[]
    for r in range(p):
        top+=1;u=top;used.append(u);line=[i+1 for i in range(r,57,p)]
        for x in line:sol.add_clause([-guard[p],-x,u])
        atmost(line,4,guard[p])
    atmost(used,5,guard[p])
bench=[sum(sq(1+24*i) for i in range(n)) for n in range(55)]
bounds={}
for h in range(1,12):
    for r in range(h):
        line=tuple(range(r,57,h))
        for cap in sorted(set(bench[6:])):
            n=min(len(line),max(i for i in range(6,55) if bench[i]==cap))
            if n>cap:
                for j in range(len(line)-n+1):
                    w=line[j:j+n]
                    bounds[w]=min(bounds.get(w,57),cap)
for w,cap in bounds.items():
    if len(w)<=18:atmost([1+i for i in w],cap)
bounds=[(bm(w),w,c) for w,c in bounds.items()]
target=shape(tuple(i for i in range(52) if sq(1+24*i)))
top+=1;symguard=top
top+=1;shortguard=top
symban=set();shortban=set();orbitban=set()
def ban(s,seen,g=0):
    if s in seen:return
    seen.add(s)
    for w in places(s):sol.add_clause(([-g] if g else [])+[-i-1 for i in w])

def find(primes,sym,short,limit):
    assumptions=[guard[p] for p in primes]+([symguard] if sym else [])+([shortguard] if short else [])
    end=min(start+253,monotonic()+limit)
    best=None; bestscore=None
    for it in range(1000):
        if monotonic()>end:break
        sol.conf_budget(18000)
        ans=sol.solve_limited(assumptions=assumptions)
        if ans is False:break
        if ans is not True:continue
        v=tuple(sorted(x-1 for x in sol.get_model() if 1<=x<=57))
        m=bm(v)
        cuts=[(w,c) for b,w,c in bounds if (m&b).bit_count()>c]
        if cuts:
            for w,c in cuts:atmost([i+1 for i in w],c)
            continue
        fails=[w for j in range(6) if len(w:=tuple(i for i in v if j<=i<j+52))==12 and shape(w)!=target]
        if fails:
            for w in fails:
                for t in places(shape(w)):sol.add_clause([-i-1 for i in t])
            continue
        sex=Counter(shape(t) for t in combinations(v,6))
        bad=[s for s in sex if orbit(s)[0] in sourcekeys]
        if bad:
            for s in bad:ban(s,orbitban)
            continue
        sy=[s for s in sex if orbit(s)[1]>1 and s not in wit6]
        sh=[s for s in sex if s[-1]<=18 and s not in wit6]
        for s in sy:ban(s,symban,symguard)
        for s in sh:ban(s,shortban,shortguard)
        f=[t for t in combinations(v,5) if (s:=shape(t))[-1]<=18 and s not in wit5]
        score=(len(sy)+len(sh),len(f),len(sy))
        if bestscore is None or score<bestscore:
            bestscore=score;best=v
            print("Model",v,"protected",primes,"unwitnessed symmetry / short six / short five",
                  len(sy),len(sh),len(f),"quartet shapes",len({shape(t) for t in combinations(v,4)}),
                  "elapsed",round(monotonic()-start,1),flush=True)
        if (sym and sy) or (short and sh):continue
        if sym and short:
            ss=[s for s in sex if orbit(s)[1]>1 or s[-1]<=18]
            print("STRONG SURVIVOR",v,"explicit sextuple witnesses",
                  [(s,*wit6[s]) for s in ss],"unwitnessed short five placements",f,flush=True)
            return v
        sol.add_clause([-1-i for i in v])
        if it>10:break
    print("Pass",primes,sym,short,"best",best,bestscore,"elapsed",round(monotonic()-start,1),flush=True)
    return None

for ps,limit in (((7,11),55),((7,),55),((11,),50),((),85)):
    v=find(ps,True,True,limit)
    if v:break
sol.delete()
```
