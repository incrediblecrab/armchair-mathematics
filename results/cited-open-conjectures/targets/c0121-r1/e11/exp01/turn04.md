```python
from collections import defaultdict
from functools import cache, lru_cache
from itertools import product
from math import comb, gcd
from fractions import Fraction
from time import monotonic
from shutil import which

W = 128
Z = 1 << W
MASK = Z - 1
ONE = {0: 1}
I = (1, 3, 5)
L0 = ((0,2),(2,4),(2,7),(4,6),(4,7))
R0 = ((0,6),(1,6),(2,4),(2,6),(4,6))
P = ((0,1),(1,0))
Q = ((1,2),(2,1))
BASE = ((0,0,1),(1,1,1),(2,2,2))
BL = (-1,1,-1,-2,0)
BR = (-2,-1,-2,1,-1)

def pack(t):
    return sum(x << (7*i) for i,x in enumerate(t))

def dec(k):
    t = []
    for _ in range(5):
        d = (k+64)%128-64
        t.append(d)
        k = (k-d)//128
    assert k == 0
    return tuple(t)

def digits(x):
    v = []
    while x:
        v.append(x & MASK)
        x >>= W
    return tuple(v)

def low(x):
    return ((x & -x).bit_length()-1)//W

def mul(f,g):
    if f is ONE: return g
    if g is ONE: return f
    h = defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():
            h[k+l] += x*y
    return dict(h)

def ev(f):
    return sum(sum(digits(x)) for x in f.values())

class Half:
    def __init__(self,T,right):
        D = {e:1 << (7*i) for i,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7): return {0:Z}
            if j==i+1: return ONE
            if (i,j) in D: return {D[i,j]:1}
            c,d = next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z = sorted((i,j,c,d))
            f = mul(arc(w,x),arc(y,z)).copy()
            for k,v in mul(arc(w,z),arc(x,y)).items():
                f[k] = f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        A = [arc(0,i) for i in I]
        B = [arc(i,7) for i in I]
        self.f = B+A if right else A+B
        self.local = mul(arc(3,5),arc(5,7)) if right else ONE
        self.e = list(map(ev,self.f))
        assert max(abs(v) for f in self.f for k in f for v in dec(k))*12 + max(abs(v) for k in self.local for v in dec(k)) < 64
        @lru_cache(maxsize=192)
        def poly(p):
            if not any(p): return self.local
            i = max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t = list(p)
            t[i] -= 1
            return mul(poly(tuple(t)),self.f[i])
        self.poly = poly
    def get(self,d,s):
        return self.poly(s+tuple(x-y for x,y in zip(d,s)))

@lru_cache(maxsize=65536)
def content(x):
    g = 0
    while x and g!=1:
        g = gcd(g,x&MASK)
        x >>= W
    return g

def norm(v):
    h = min(low(x) for x in v if x)*W
    g = 0
    for x in v:
        g = gcd(g,content(x))
        if g==1: break
    return tuple((x >> h)//g for x in v)

def add(D,k,n,w):
    if k in D: D[k][0] += n
    else: D[k] = [n,w]

def halfclasses(H,d,ss,seen):
    D = {}
    for i,s in enumerate(ss):
        for k,x in H.get(d,s).items():
            D.setdefault(k,[]).append((i,x))
    assert seen.isdisjoint(D), "A fixed off-z exponent occurs at two allocation totals"
    seen.update(D)
    C = {}
    for k,it in D.items():
        js,xs = zip(*it)
        add(C,(js,norm(xs)),1,k)
    return C

@lru_cache(maxsize=131072)
def audit(x):
    v = digits(x >> (low(x)*W))
    if 0 in v: return -1,0,0,0
    num,den,idx = 0,0,0
    for i in range(1,len(v)-1):
        u,d = v[i]**2,v[i-1]*v[i+1]
        if not den or u*den<num*d:
            num,den,idx = u,d,i
    return max(0,len(v)-2),num,den,idx

def scan(L,R,ip,iq,a,b,deadline):
    E = BASE+tuple((l,r,w) for (l,r),w in ((P[ip],a),(Q[iq],b)) if w)
    dl = tuple(sum(w for l,r,w in E if l==j) for j in range(3))
    dr = tuple(sum(w for l,r,w in E if r==j) for j in range(3))
    mass = ev(R.local)
    for i,j,w in E:
        mass *= (L.e[i]*R.e[j]+L.e[i+3]*R.e[j+3])**w
    assert mass<Z
    A = defaultdict(list)
    for xs in product(*(range(w+1) for l,r,w in E)):
        s,t,m = [0]*3,[0]*3,1
        for (l,r,w),x in zip(E,xs):
            s[l]+=x; t[r]+=x; m*=comb(w,x)
        A[sum(s)].append((tuple(s),tuple(t),m))
    def exact(k,l):
        x = sum(m*L.get(dl,s).get(k,0)*R.get(dr,t).get(l,0)
                for aa in A.values() for s,t,m in aa)
        h = low(x)
        return dec(k),dec(l),h-sum(dl),digits(x>>(W*h))
    if a==b==0 and L is left and R is right:
        assert exact(pack(BL),pack(BR))[-2:] == (0,(52,12,1))
    seenL,seenR = set(),set()
    n=nt=pairs=0
    bn=bd=0
    for S,aa in sorted(A.items()):
        ss=sorted({s for s,t,m in aa}); ts=sorted({t for s,t,m in aa})
        si={s:i for i,s in enumerate(ss)}; tj={t:i for i,t in enumerate(ts)}
        adj=[[] for _ in ss]
        for s,t,m in aa: adj[si[s]].append((tj[t],m))
        fc=halfclasses(L,dl,ss,seenL); gc=halfclasses(R,dr,ts,seenR)
        leftvec={}
        for (ii,xx),(nm,k) in fc.items():
            tr=[0]*len(ts)
            for i,x in zip(ii,xx):
                for j,m in adj[i]: tr[j]+=m*x
            add(leftvec,norm(tr),nm,k)
        groups=defaultdict(list)
        for (jj,yy),(nn,l) in gc.items(): groups[jj].append((yy,nn,l))
        for jj,group in groups.items():
            if monotonic()>deadline: raise TimeoutError((S,n,nt,pairs))
            # Discard only states for which the opposite side contributes zero.
            Lg=defaultdict(dict)
            for tr,(nm,k) in leftvec.items():
                ii=tuple(i for i,j in enumerate(jj) if tr[j])
                if ii:
                    add(Lg[ii],norm(tuple(tr[jj[i]] for i in ii)),nm,k)
            for ii,fl in Lg.items():
                rg={}
                for yy,nn,l in group:
                    add(rg,norm(tuple(yy[i] for i in ii)),nn,l)
                for xx,(nm,k) in fl.items():
                    for yy,(nn,l) in rg.items():
                        x=sum(u*v for u,v in zip(xx,yy))
                        ni,num,den,idx=audit(x)
                        if ni<0 or (den and num<den):
                            raise ArithmeticError(("full row failure",ip,iq,a,b,exact(k,l),idx))
                        pairs+=1; n+=nm*nn; nt+=ni*nm*nn
                        if den and (not bd or num*bd<bn*den):
                            bn,bd,bk,bl,bi=num,den,k,l,idx
    if bd:
        w=exact(bk,bl); v=w[-1]
        assert bn*v[bi-1]*v[bi+1]==bd*v[bi]**2
        witness=(Fraction(bn,bd),*w,bi)
    else: witness=None
    return n,nt,pairs,witness

left,right=Half(L0,False),Half(R0,True)
cases=[(ip,iq,a,b) for a,b in product(range(5),repeat=2)
       for ip in range(2 if a else 1) for iq in range(2 if b else 1)]
# First a full baseline and the four unrestricted degree-two scans, then
# the power grid for the connector pair with the smallest translated ratio.
priority=[(0,0,0,0)]+[(i,j,1,1) for i,j in product(range(2),repeat=2)]
todo=list(dict.fromkeys(priority+sorted(cases,key=lambda c:(c[:2]!=(0,1),sum(c[2:]),c))))
print("Unrestricted recorded seed; native compilers available:",which("g++"),which("clang++"),flush=True)
start=monotonic(); total=triples=done=0; best=None
for c in todo:
    t=monotonic()
    try: n,nt,np,w=scan(left,right,*c,start+262)
    except TimeoutError as e:
        print("Incomplete, excluded from totals:",c,e,flush=True)
        break
    done+=1; total+=n; triples+=nt
    if w and (best is None or w[0]<best[0]):
        best=(w[0],c,w[1:])
        print("New tightest unrestricted row:",best,flush=True)
    print(c,"rows/triples/reduced pairs/min",n,nt,np,str(w[0]) if w else "-",round(monotonic()-t,2),flush=True)
print("COMPLETE CASE TOTALS",done,total,triples,"tightest",best,flush=True)
```
