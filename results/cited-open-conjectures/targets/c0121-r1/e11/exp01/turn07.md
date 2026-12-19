```python
from collections import defaultdict, Counter
from functools import cache, lru_cache
from itertools import product, combinations_with_replacement
from math import comb, gcd
from fractions import Fraction
from time import monotonic

W=128; Z=1<<W; MASK=Z-1; ONE={0:1}
I=(1,3,5); PS=((0,1),(1,0)); QS=((1,2),(2,1))
BASE=((0,0,1),(1,1,1),(2,2,2))
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
TT=sorted(triang(0,7))
def low(x):return ((x&-x).bit_length()-1)//W
@lru_cache(maxsize=131072)
def digits(x):
    v=[]
    while x:v.append(x&MASK);x>>=W
    return tuple(v)
def ev(f):return sum(sum(digits(x)) for x in f.values())
def dec(k):
    t=[]
    for i in range(5):
        d=(k+64)%128-64;t.append(d);k=(k-d)//128
    assert not k
    return tuple(t)
def mul(f,g):
    if f is ONE:return g
    if g is ONE:return f
    h=defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():h[k+l]+=x*y
    return dict(h)
class Half:
    def __init__(self,T,right):
        D={e:1<<(7*i) for i,e in enumerate(T)}; self.T=T
        @cache
        def arc(i,j):
            if (i,j)==(0,7):return {0:Z}
            if j==i+1:return ONE
            if (i,j) in D:return {D[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((c,d,i,j)); f=mul(arc(w,x),arc(y,z)).copy()
            for k,v in mul(arc(w,z),arc(x,y)).items():f[k]=f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        A=[arc(0,i) for i in I];B=[arc(i,7) for i in I]
        self.f=B+A if right else A+B
        self.local=mul(arc(3,5),arc(5,7)) if right else ONE
        self.e=list(map(ev,self.f))
        assert 12*max(abs(v) for f in self.f for k in f for v in dec(k))+max(abs(v) for k in self.local for v in dec(k))<64
        @lru_cache(maxsize=160)
        def poly(p):
            if not any(p):return self.local
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t)),self.f[i])
        self.poly=poly
    def get(self,d,s):return self.poly(s+tuple(x-y for x,y in zip(d,s)))
def prep(c):
    ip,iq,a,b=c
    E=BASE+tuple((i,j,w) for (i,j),w in ((PS[ip],a),(QS[iq],b)) if w)
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    A=defaultdict(list)
    for xs in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (l,r,w),x in zip(E,xs):s[l]+=x;t[r]+=x;m*=comb(w,x)
        A[sum(s)].append((tuple(s),tuple(t),m))
    return E,dl,dr,A

# If every ordered midpoint mixed term is nonnegative after symmetrizing,
# summing over allocation pairs certifies the actual inequality. Insist
# also on interval support for the union. Only a failed screen needs an
# actual weighted row; the failed screen is NOT itself a counterexample.
@lru_cache(maxsize=262144)
def primitive(x):
    return x//gcd(*digits(x))
@lru_cache(maxsize=262144)
def shape(x,y):
    h=W*min(low(x),low(y))
    return primitive(x)>>h,primitive(y)>>h
@lru_cache(maxsize=262144)
def compatible(x,y):
    h=W*min(low(x),low(y));v=digits(x>>h);w=digits(y>>h)
    n=max(len(v),len(w))
    v=(0,)+v+(0,)*(n+1-len(v));w=(0,)+w+(0,)*(n+1-len(w))
    for k in range(1,n+1):
        if not (v[k] or w[k]) or 2*v[k]*w[k]<v[k-1]*w[k+1]+v[k+1]*w[k-1]:
            return False
    return True

def pool(HH,d,states,deadline):
    C=defaultdict(dict)
    for H in HH:
        seen=set()
        for ss in states:
            D={}
            for s in ss:
                for k,x in H.get(d,s).items():D.setdefault(k,[]).append((s,x))
            assert seen.isdisjoint(D);seen.update(D)
            for k,it in D.items():
                for (s,x),(t,y) in combinations_with_replacement(it,2):
                    g=C[s,t];p=shape(x,y)
                    if p in g:g[p][0]+=1
                    else:g[p]=[1,(H,k)]
        H.poly.cache_clear()
        if monotonic()>deadline:raise TimeoutError(("half pool",H.T))
    return C

def run(LL,RR,c,deadline):
    E,dl,dr,A=prep(c)
    bound=max(ev(R.local) for R in RR)
    for i,j,w in E:bound*=(max(L.e[i] for L in LL)*max(R.e[j] for R in RR)+max(L.e[i+3] for L in LL)*max(R.e[j+3] for R in RR))**w
    assert bound<Z
    FL=pool(LL,dl,[sorted({s for s,t,m in aa}) for aa in A.values()],deadline)
    GR=pool(RR,dr,[sorted({t for s,t,m in aa}) for aa in A.values()],deadline)
    print("pooled half state-pair shapes",c,len(LL),len(RR),sum(map(len,FL.values())),sum(map(len,GR.values())),flush=True)
    total=bad=tests=badtests=0;worst=None;seen=set()
    for S,aa in A.items():
        for (s,t,m),(u,v,n) in combinations_with_replacement(aa,2):
            lrev=s>u;rrev=t>v
            gl=FL.get((u,s) if lrev else (s,u),{})
            gr=GR.get((v,t) if rrev else (t,v),{})
            for (f1,f2),(nf,kw) in gl.items():
                if lrev:f1,f2=f2,f1
                for (g1,g2),(ng,lw) in gr.items():
                    if rrev:g1,g2=g2,g1
                    x,y=f1*g1,f2*g2
                    total+=nf*ng;tests+=1
                    if compatible(x,y):continue
                    bad+=nf*ng;badtests+=1
                    if (kw,lw) in seen:continue
                    seen.add((kw,lw))
                    H,k=kw;G,l=lw
                    full=sum(m0*H.get(dl,ss).get(k,0)*G.get(dr,tt).get(l,0) for ss,tt,m0 in aa)
                    h=low(full);vec=digits(full>>(h*W))
                    ratios=[Fraction(b*b,a*c) for a,b,c in zip(vec,vec[1:],vec[2:]) if a*c]
                    witness=H.T,G.T,dec(k),dec(l),h-sum(dl),vec
                    if 0 in vec or any(r<1 for r in ratios):raise ArithmeticError(("full row failure",c,witness))
                    if ratios and (worst is None or min(ratios)<worst[0]):worst=(min(ratios),witness)
            if monotonic()>deadline:raise TimeoutError(("join",S,total,bad,tests,badtests,len(seen),worst))
    print("all allocation-pair occurrences, unresolved occurrences, distinct shape tests, unresolved shape tests, full representatives checked, smallest representative ratio:",total,bad,tests,badtests,len(seen),worst,flush=True)

LL=[Half(T,False) for T in TT];RR=[Half(T,True) for T in TT]
L0=Half(((0,2),(2,4),(2,7),(4,6),(4,7)),False)
R0=Half(((0,6),(1,6),(2,4),(2,6),(4,6)),True)
start=monotonic();deadline=start+263
for ls,rs,c in [(LL,RR,(0,0,1,1)),(LL,RR,(0,0,2,2)),([L0],[R0],(0,0,4,4)),
                (LL,RR,(1,0,2,2)),(LL,RR,(0,0,4,4))]:
    t=monotonic()
    try:run(ls,rs,c,deadline)
    except TimeoutError as e:print("Incomplete:",c,e,flush=True);break
    print("seconds",round(monotonic()-t,2),flush=True)
```
