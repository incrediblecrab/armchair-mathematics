```python
from time import monotonic
import base64,zlib
src=r'''
from itertools import product
from functools import cache,lru_cache
from collections import defaultdict
from fractions import Fraction
from math import comb,gcd
from time import monotonic

W=128
Z=1<<W
MASK=Z-1
U={0:1}
I=(1,3,5)
L0=((0,2),(2,4),(2,7),(4,6),(4,7))
R0=((0,6),(1,6),(2,4),(2,6),(4,6))
P=((0,1),(1,0))
Q=((1,2),(2,1))
BASE=((0,0,1),(1,1,1),(2,2,2))
BL=(-1,1,-1,-2,0)
BR=(-2,-1,-2,1,-1)
def pack(t): return sum(x<<(7*i) for i,x in enumerate(t))
def dec(k):
    t=[]
    for i in range(5):
        d=(k+64)%128-64;t.append(d);k=(k-d)//128
    assert not k
    return tuple(t)
def mul(f,g):
    if f is U:return g
    if g is U:return f
    h=defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():h[k+l]+=x*y
    return dict(h)
def vals(x):
    v=[]
    while x:v.append(x&MASK);x>>=W
    return tuple(v)
def ev(f):return sum(sum(vals(x)) for x in f.values())
class Half:
    def __init__(self,T,right):
        D={e:1<<(7*i) for i,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7):return {0:Z}
            if j==i+1:return U
            if (i,j) in D:return {D[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((i,j,c,d))
            f=mul(arc(w,x),arc(y,z)).copy()
            for k,v in mul(arc(w,z),arc(x,y)).items():f[k]=f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        self.right=right
        A=[arc(0,i) for i in I];B=[arc(i,7) for i in I]
        self.f=B+A if right else A+B
        self.local=mul(arc(3,5),arc(5,7)) if right else U
        self.e=list(map(ev,self.f))
        @lru_cache(maxsize=160)
        def poly(p,loc):
            if not any(p):return self.local if loc else U
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t),loc),self.f[i])
        self.poly=poly
    def get(self,d,s,loc):return self.poly(s+tuple(x-y for x,y in zip(d,s)),loc)

def alloc(E):
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    A=[]
    for xs in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (l,r,w),x in zip(E,xs):s[l]+=x;t[r]+=x;m*=comb(w,x)
        A.append((tuple(s),tuple(t),m))
    return dl,dr,A
def masks(H,d,A,side,shift):
    states=defaultdict(int)
    for i,rec in enumerate(A):states[rec[side]]|=1<<i
    D=defaultdict(int)
    for s,ms in states.items():
        for k in H.get(d,s,False):D[k+shift]|=ms
    return D
@lru_cache(maxsize=65536)
def content(x):
    g=0
    while x and g!=1:g=gcd(g,x&MASK);x>>=W
    return g
def classes(H,d,states,loc,mask):
    out={}
    for S in sorted(set(map(sum,states))):
        ss=sorted(s for s in states if sum(s)==S)
        D={}
        for i,s in enumerate(ss):
            for k,x in H.get(d,s,loc).items():
                if mask is None or k in mask:D.setdefault(k,[]).append((i,x))
        cls={}
        for k,it in D.items():
            h=min((x&-x).bit_length()-1 for _,x in it)//W
            g=0
            for _,x in it:
                g=gcd(g,content(x))
                if g==1:break
            sig=(0 if mask is None else mask[k],tuple((i,(x>>(W*h))//g) for i,x in it))
            if sig in cls:cls[sig][0]+=1
            else:cls[sig]=[1,k]
        out[S]=(ss,cls)
    return out

def scan(L,R,ip,iq,a,b,target=True):
    C=tuple((l,r,w) for (l,r),w in ((P[ip],a),(Q[iq],b)) if w)
    E=BASE+C
    mass=ev(R.local)
    for i,j,w in E:mass*=(L.e[i]*R.e[j]+L.e[i+3]*R.e[j+3])**w
    assert mass<Z
    dl,dr,A=alloc(E)
    ml=mr=None
    if target:
        el,er,A0=alloc(C)
        ml=masks(L,el,A0,0,pack(BL));mr=masks(R,er,A0,1,pack(BR))
    FL=classes(L,dl,{s for s,t,m in A},False,ml)
    GR=classes(R,dr,{t for s,t,m in A},True,mr)
    n=nt=pairs=0
    best=None
    def exact(k,l):
        x=sum(m*L.get(dl,s,False).get(k,0)*R.get(dr,t,True).get(l,0) for s,t,m in A)
        h=((x&-x).bit_length()-1)//W
        return dec(k),dec(l),h-4-a-b,vals(x>>(W*h))
    for S,(ss,fc) in FL.items():
        ts,gc=GR[S]
        if not fc or not gc:continue
        si={s:i for i,s in enumerate(ss)};tj={t:j for j,t in enumerate(ts)}
        adj=[[] for s in ss]
        for s,t,m in A:
            if sum(s)==S:adj[si[s]].append((tj[t],m))
        gs=defaultdict(list)
        for (tm,r),(nn,l) in gc.items():gs[tm].append((r,nn,l))
        for (sm,f),(nm,k) in fc.items():
            tr=[0]*len(ts)
            for i,x in f:
                for j,m in adj[i]:tr[j]+=m*x
            for tm,gg in gs.items():
                if target and not sm&tm:continue
                for r,nn,l in gg:
                    x=sum(tr[j]*y for j,y in r)
                    if not x:
                        assert not target
                        continue
                    pairs+=1;n+=nn*nm
                    h=((x&-x).bit_length()-1)//W
                    v=vals(x>>(W*h))
                    if 0 in v:raise ValueError(("hole",ip,iq,a,b,exact(k,l)))
                    nt+=nm*nn*max(0,len(v)-2)
                    for i in range(1,len(v)-1):
                        num=v[i]**2;den=v[i-1]*v[i+1]
                        if num<den:raise ValueError(("deficit",ip,iq,a,b,exact(k,l),i))
                        if best is None or num*best[1]<den*best[0]:best=(num,den,k,l,i)
    witness=None
    if best:
        num,den,k,l,i=best
        w=exact(k,l);v=w[-1]
        assert num*v[i-1]*v[i+1]==den*v[i]**2
        witness=(Fraction(num,den),*w,i)
    return n,nt,pairs,witness

def cases():
    return [(ip,iq,a,b) for a,b in sorted(product(range(5),repeat=2),key=lambda t:(sum(t),t)) for ip in range(2 if a else 1) for iq in range(2 if b else 1)]
'''
print("Reusable standalone engine:",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
exec(src)
L,R=Half(L0,False),Half(R0,True)
n=nt=ncase=0;best=None;start=monotonic()
for c in cases():
    t=monotonic()
    nr,ni,np,w=scan(L,R,*c)
    if ncase==0:assert w[2:]==(BR,0,(52,12,1),1) and w[1]==BL
    if best is None or w[0]<best[0]:best=(w[0],c,w[1:])
    n+=nr;nt+=ni;ncase+=1
    print(c,nr,ni,np,str(w[0]),"s",round(monotonic()-t,2),flush=True)
    if monotonic()-start>210:break
print("TOTAL translated",ncase,n,nt,best,flush=True)
```
