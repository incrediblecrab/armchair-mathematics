```python
from pathlib import Path
from tempfile import mkdtemp
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
import pickle
from sympy import factorint, primerange

state = Path("/tmp/triple70-hxmbl37a/curves.pkl")
work = state.parent if state.is_file() else Path(mkdtemp(prefix="triple70-"))

core = r'''
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def add(P,Q,A,B,p=0):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if ((y+w)%p if p else y+w)==0: return None
        a,b=3*x*x+2*(A+B)*x+A*B,2*y
    else:
        a,b=w-y,z-x
    s=a*pow(b,-1,p)%p if p else F(a,b)
    u=s*s-A-B-x-z
    if p: u%=p
    v=s*(x-u)-y
    return (u,v%p if p else v)

def neg(P,p=0):
    if P is None: return None
    return (P[0],(-P[1])%p if p else -P[1])

def red(P,p):
    if P is None: return None
    x,y=map(F,P)
    if x.denominator%p==0: return None
    return tuple(t.numerator*pow(t.denominator,-1,p)%p for t in (x,y))

def mul(P,k,A,B):
    if k<0: return mul(neg(P),-k,A,B)
    R=None
    while k:
        if k&1: R=add(R,P,A,B)
        k//=2
        if k: P=add(P,P,A,B)
    return R

@lru_cache(None)
def masks(p,sign):
    good={k*k%p for k in range(p)}
    allowed=[int((z in good)==sign or z==0) for z in range(p)]
    return [sum(allowed[(t+j)%p]<<(j+69) for j in range(-69,70))
            for t in range(p)]

def possible(mask):
    if mask.bit_count()<=3: return False
    a=b=-1000
    while mask:
        bit=mask&-mask
        c=bit.bit_length()-1
        if c-a<=13 and a!=69: return True
        a,b=b,c
        mask-=bit
    return False

@lru_cache(1024)
def exact_hits(d,p,v):
    a=p*p; q=d*v*v
    return tuple(j for j in range(-69,70) if sq(a+j*q))

def sweep(data):
    counts=Counter()
    windows=defaultdict(set)
    disjoint=defaultdict(set)
    curvejoins=Counter()
    origin={}
    for (d,i,K),(U,T,raw) in data.items():
        A,B=d*i,d*K
        G=[(F(u,v*v),F(y,v**3)) for u,y,v in raw]
        DT=set(add(P,P,A,B) for P in T)
        todo=[]
        for P in T:
            counts["torsion points tested"]+=1
            if P is not None:
                x=F(P[0])
                if x>0 and all(sq(t.numerator) and sq(t.denominator)
                               for t in (x,x+A,x+B)):
                    todo.append(((),P,P))
        # Independence modulo torsion in E/2E means all coefficients must
        # be even; the torsion translate must belong to 2T. Negation fixes X.
        active=[(c,t,((1<<139)-1)^((1<<K)-1))
                for c in product(range(-32,33,2),repeat=len(G))
                if next((v for v in c if v),0)>0 for t in DT]
        counts["nontorsion abscissae before sieve"]+=len(active)
        for p in primerange(149,337):
            if not active: break
            assert (2*A*B*(B-A))%p
            mult=[]
            for P in G:
                S=red(P,p); S=add(S,S,A,B,p)
                table={0:None}
                for c in range(2,33,2):
                    table[c]=add(table[c-2],S,A,B,p)
                    table[-c]=neg(table[c],p)
                mult.append(table)
            tr={t:red(t,p) for t in DT}
            mask=masks(p,pow(d,(p-1)//2,p)==1)
            inv=pow(d,-1,p)
            keep=[]
            for c,t,m in active:
                P=tr[t]
                for h,tab in zip(c,mult): P=add(P,tab[h],A,B,p)
                # Reduction to infinity imposes no finite-abscissa filter.
                if P is not None: m &= mask[P[0]*inv%p]
                if possible(m): keep.append((c,t,m))
            active=keep
        counts["nontorsion abscissae surviving modular join"]+=len(active)
        for c,t,_ in active:
            P=t
            for h,S in zip(c,G): P=add(P,mul(S,h,A,B),A,B)
            todo.append((c,t,P))
        for c,t,P in todo:
            x=F(P[0])
            assert x>0 and all(sq(z.numerator) and sq(z.denominator)
                               for z in (x,x+A,x+B))
            p,v=isqrt(x.numerator),isqrt(x.denominator)
            key=d,p,v
            hits=exact_hits(*key)
            assert all(j in hits for j in (0,i,K))
            starts=set(); sep=set()
            for e,f,g in zip(hits,hits[1:],hits[2:]):
                if e==0 or g-e>13: continue
                rr=range(max(K,g)-69,min(0,e)+1)
                starts.update(rr)
                if g<=0 or e>=K: sep.update(rr)
            if starts:
                counts["exact joined curve/abscissa pairs"]+=1
                curvejoins[d,i,K]+=1
                windows[key].update(starts)
                disjoint[key].update(sep)
                origin.setdefault(key,(i,K,c,t,raw))
    return counts,windows,disjoint,curvejoins,origin

def summarize(windows):
    hist=Counter(); winners=defaultdict(set); by_d=Counter()
    for (d,p,v),starts in windows.items():
        if not starts: continue
        hits=exact_hits(d,p,v)
        q=d*v*v
        m=max(sum(s<=j<s+70 for j in hits) for s in starts)
        hist[m]+=1; by_d[d]=max(by_d[d],m)
        if m>=13:
            for s in starts:
                if sum(s<=j<s+70 for j in hits)==m:
                    winners[m].add((q,p*p+s*q))
    return hist,winners,by_d
'''
(work/"sweep.py").write_text(core)
exec(core)

if state.is_file():
    with state.open("rb") as f: data=pickle.load(f)
else:
    # Rebuild the previous turn's available generators if /tmp did not persist.
    def insert(b,x):
        while x:
            k=x.bit_length()-1
            if k not in b: b[k]=x; return True
            x^=b[k]
        return False

    def gclass(z,ps):
        m=int(z<0); z=abs(z)
        for j,p in enumerate(ps,1):
            while z%p==0: z//=p; m^=1<<j
        assert sq(z)
        return m

    data={}
    for d in range(1,31):
        if any(d%(j*j)==0 for j in range(2,isqrt(d)+1)): continue
        for K in range(2,12):
            for i in range(1,K):
                A,B=d*i,d*K
                ps=sorted(factorint(2*A*B*(B-A)))
                def key(u,v):
                    w=[u,u+A*v*v,u+B*v*v]
                    for j in range(3):
                        if not w[j]: w[j]=w[(j+1)%3]*w[(j+2)%3]
                    return gclass(w[0],ps)|(gclass(w[1],ps)<<(len(ps)+1))
                T=[None,(0,0),(-A,0),(-B,0)]
                if sq(A) and sq(B):
                    x=isqrt(A*B); P=(x,isqrt(x*(x+A)*(x+B)))
                    T+=[add(P,R,A,B) for R in T]
                basis={}
                for P in T:
                    if P is not None:
                        x=F(P[0]); insert(basis,key(x.numerator,isqrt(x.denominator)))
                sf=[1]; cand=[]
                for l in factorint(A*B): sf += [s*l for s in sf]
                for s in sf:
                    for m in range(1,isqrt(16384//s)+1):
                        z=s*m*m
                        for v in range(1,25):
                            if gcd(z,v)>1: continue
                            for u in ((z,-z) if A*v*v<z<B*v*v else (z,)):
                                f=u*(u+A*v*v)*(u+B*v*v)
                                if sq(f): cand.append((max(z,v*v),v,u,isqrt(f)))
                G=[(u,y,v) for _,v,u,y in sorted(cand) if insert(basis,key(u,v))]
                data[d,i,K]=(None,T,G)
    with (work/"curves.pkl").open("wb") as f: pickle.dump(data,f)
assert Counter(len(G) for U,T,G in data.values())=={0:516,1:485,2:44}

counts,wins,sep,cj,origin=sweep(data)
print("State directory:",work)
print("Counts:",dict(counts))
print("Distinct first-triple curves with joins:",len(cj))
for label,windows in (("all joins",wins),("disjoint interiors",sep)):
    hist,winners,by_d=summarize(windows)
    print(label,"distinct anchors by best:",sorted(hist.items()),
          "by squareclass:",sorted(by_d.items()))
    for m in sorted(winners):
        pairs=sorted(winners[m])
        print("score",m,"distinct (q,a):",len(pairs),"steps:",sorted({q for q,a in pairs}))
        for q,a in [next(t for t in pairs if t[0]==q) for q in sorted({q for q,a in pairs})][:12]:
            print("certificate (q,a,index/root pairs):",q,a,
                  [(j,isqrt(a+j*q)) for j in range(70) if sq(a+j*q)])
with (work/"joins.pkl").open("wb") as f:
    pickle.dump((dict(wins),dict(sep),dict(cj),origin),f)
```
