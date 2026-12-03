```python
from pathlib import Path
import tempfile, ctypes.util, importlib.util, shutil

run = Path(tempfile.mkdtemp(prefix="lookup-g2-"))
print("audit directory:", run)
print("modules:", {p: bool(importlib.util.find_spec(p)) for p in ("islpy", "z3", "ppl", "pysmt")})
print("libraries:", {p: ctypes.util.find_library(p) for p in ("isl", "z3", "barvinok")})
print("executables:", {p: shutil.which(p) for p in ("z3", "isl", "iscc", "cvc5")})

core = r'''
from collections import deque
from functools import lru_cache

# Coordinates are evaluations of the short and long finite simple roots.
R = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
I = (1,0,0,1)
def av(A,v):
    a,b,c,d=A; x,y=v
    return (a*x+b*y,c*x+d*y)
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inv(A):
    a,b,c,d=A; det=a*d-b*c
    return (d*det,-b*det,-c*det,a*det)
M0=(1,0,-3,-1); M1=(-1,0,3,1); M2=(1,1,0,-1)
mats=[I]
for H in mats:
    for G in (M1,M2):
        K=mm(H,G)
        if K not in mats: mats.append(K)
assert len(mats)==12
mid={H:i for i,H in enumerate(mats)}
mul=[[mid[mm(H,G)] for G in mats] for H in mats]
finv=[mid[inv(H)] for H in mats]
E=(0,0,0)
sim=((0,1,mid[M0]),(0,0,mid[M1]),(0,0,mid[M2]))
def prod(u,v):
    x,y,h=u; X,Y,j=v
    a,b=av(mats[h],(X,Y))
    return (x+a,y+b,mul[h][j])
def strips(u):
    x,y,h=u; c,d=av(mats[h],(1,1))
    return tuple(i*x+j*y+(i*c+j*d)//12 for i,j in R)
def length(u): return sum(map(abs,strips(u)))
@lru_cache(None)
def word(u):
    if u==E: return ()
    L=length(u)
    for s,g in enumerate(sim):
        v=prod(u,g)
        if length(v)<L: return word(v)+(s,)
    raise AssertionError(u)
def fromword(W):
    u=E
    for s in W: u=prod(u,sim[s])
    return u

# One shortest word for each of the two translations and the residual suffix.
def chart(w):
    x,y,j=w
    c,d=av(mats[j],(1,1))
    for p,P in enumerate(mats):
        v=av(inv(P),(12*x+c,12*y+d))
        if min(v)>0: break
    else: raise AssertionError(w)
    h=mul[finv[p]][j]
    c,d=av(mats[h],(1,1))
    f=(int(c<0),int(d<0))
    D=av(inv(P),(x,y))
    a,b=D[0]-f[0],D[1]-f[1]
    assert min(a,b)>=0
    return p,h,a,b
@lru_cache(None)
def blocks(p,h):
    P=mats[p]; c,d=av(mats[h],(1,1))
    A=(*av(P,(1,0)),0); B=(*av(P,(0,1)),0)
    F=(*av(P,(int(c<0),int(d<0))),mul[p][h])
    return word(A),word(B),word(F)

# The six affine-reflection families, t_(k*v) S, k integral.
dirs={}
for H in mats:
    for G,v in ((M1,(2,-3)),(M2,(-1,2))):
        S=mid[mm(mm(H,G),inv(H))]
        V=av(H,v)
        if next(a for a in V if a)<0: V=tuple(-a for a in V)
        assert S not in dirs or dirs[S]==V
        dirs[S]=V
assert len(dirs)==6

# Greedy subword recognizer. Right multiplication crosses exactly one strip
# wall. It is a descent iff it moves that strip's coordinate toward zero.
cross={}
for h in range(12):
    u=(0,0,h); c=strips(u)
    for s,g in enumerate(sim):
        v=prod(u,g); D=[(i,b-a) for i,(a,b) in enumerate(zip(c,strips(v))) if a!=b]
        assert len(D)==1 and abs(D[0][1])==1
        cross[h,s]=(*D[0],v[2])
def greedy(u,W):
    C=list(strips(u)); h=u[2]
    for s in reversed(W):
        i,d,j=cross[h,s]
        if C[i]*d<0: C[i]+=d; h=j
    return not any(C)
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v

def ball(N):
    el=[E]; ids={E:0}; L=[0]; parent=[None]
    for i,u in enumerate(el):
        if L[i]==N: break
        for s,g in enumerate(sim):
            v=prod(u,g)
            if v not in ids:
                ids[v]=len(el); el.append(v); L.append(L[i]+1); parent.append((i,s))
    return el,ids,L,parent
'''
(run/"g2.py").write_text(core)
exec(core)

N=42
el,ids,L,par=ball(N)
n=len(el)
down=[0]*n; cov=[0]*n; up=[0]*n; ideals=[1]+[0]*(n-1)
charts=set()
for v,u in enumerate(el):
    assert length(u)==L[v]
    p,h,a,b=chart(u); charts.add((p,h))
    A,B,F=blocks(p,h); W=A*a+B*b+F
    assert len(W)==L[v] and fromword(W)==u
    if not v: continue
    z,s=par[v]
    # Deleting one letter of a reduced word gives precisely the complete
    # downward reflection neighborhood, including non-covers.
    ds=[z]+[ids[prod(el[t],sim[s])] for t in bits(down[z])]
    assert len(ds)==len(set(ds))==L[v]
    for t in ds:
        down[v]|=1<<t; up[t]|=1<<v
        if L[t]+1==L[v]:
            cov[v]|=1<<t; ideals[v]|=ideals[t]
    ideals[v]|=1<<v

totals=[0]*7
sample=None
for v,w in enumerate(el):
    J=ideals[v]; P=S=0
    for x in bits(J):
        q=(J&up[x]).bit_count()+L[x]-L[v]
        assert q>=0
        if q: P|=1<<x
    S=P
    for z in bits(P): S|=down[z]
    missing=0
    for y in bits(S): missing|=cov[y]&~S
    totals=[a+b for a,b in zip(totals,(1,J.bit_count(),P.bit_count(),
                    (S&~P).bit_count(),missing.bit_count(),
                    bool(P),bool(S&~P)))]
    if missing and sample is None:
        x=next(bits(missing))
        y=next(y for y in bits(S) if cov[y]>>x&1)
        z=next(z for z in bits(P) if ideals[z]>>y&1)
        sample=tuple(word(el[i]) for i in (x,y,z,v))
    if L[v]<=13:
        p,h,a,b=chart(w); A,B,F=blocks(p,h); W=A*a+B*b+F
        for i,u in enumerate(el):
            if L[i]>L[v]: break
            assert greedy(u,W)==bool(J>>i&1)
        # Independently enumerate each reflection fiber from the endpoints in
        # I_w. Check for holes and compare the total to the deletion degree.
        byh=[[] for _ in mats]
        for j in bits(J): byh[el[j][2]].append(el[j][:2])
        for i in bits(J):
            X,Y,H=el[i]; degree=0
            for s,(dx,dy) in dirs.items():
                c,d=av(mats[s],(X,Y)); ks=[]
                for U,V in byh[mul[s][H]]:
                    if dx:
                        k,r=divmod(U-c,dx)
                        if not r and V-d==k*dy: ks.append(k)
                    elif U==c and (V-d)%dy==0: ks.append((V-d)//dy)
                if ks: assert len(ks)==max(ks)-min(ks)+1
                degree+=len(ks)
            assert degree==L[i]+(J&up[i]).bit_count()
print("N, chamber states:",N,len(charts))
print("tops, interval pairs, positive, zero with detector, cover-obstruction starts,"
      " tops with positivity, tops with a zero detector-start:",totals)
print("first obstruction (x,y,z,w; words in 0,1,2):",sample)
print("direct greedy and six-fiber cross-check through length 13 passed")
```
