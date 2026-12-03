```python
from fractions import Fraction as F
from math import factorial, prod, lcm
from collections import Counter
from pathlib import Path
from shutil import which
from ctypes.util import find_library

print("Offline table backends:", {s:which(s) for s in ("gap","gap3","sage","magma","julia","M2") if which(s)}, "libgap",find_library("gap"))
for root in map(Path, ("/usr/share/gap","/usr/lib/gap","/usr/local/share/gap","/usr/share/sagemath","/opt/gap","/opt/sagemath")):
    if root.is_dir():
        print("table resources",root,[p.name for p in root.rglob("ctosp*.tbl*")])

# Th: compute an upper bound on fixed mass for the involution action using
# only H=C_Th(t)=2_+^(1+8).A9. For EVEN-order g, its unique involution
# in <g> is conjugate to t, so its mass is counted EXACTLY by counting
# elements of H whose unique involution is t, divided by |H|.
# For ODD g commuting with t, count pairs (g,t') with t' an involution
# commuting with g; divide each H-class contribution by a lower bound
# on the number of such t'. Work over both triality modules as well as
# the deleted module, allowing either central sign in the local extension.
def par(x): return x.bit_count()%2
def qnat(x): return ((x.bit_count()+par(x))//2)%2
def pol(q,x,y): return q(x)^q(y)^q(x^y)
def xor(seq):
    z=0
    for v in seq: z^=v
    return z
def lin(cols,x): return xor(cols[i] for i in range(len(cols)) if x>>i&1)
def parts(n,k=1):
    if not n: yield ()
    for i in range(k,n+1):
        for r in parts(n-i,i): yield (i,)+r

# Hyperbolic Clifford model of the two eight-dimensional spin modules.
U=[]; V=[]; sub=list(range(256))
for _ in range(4):
    u=next(x for x in sub if x and not qnat(x))
    v=next(x for x in sub if not qnat(x) and pol(qnat,u,x))
    U.append(u); V.append(v)
    sub=[x for x in sub if not pol(qnat,u,x) and not pol(qnat,v,x)]
def letters(x):
    return [pol(qnat,x,v) for v in V],[pol(qnat,x,u) for u in U]
def cliff(x,j):
    a,b=letters(x)
    return xor(1<<(j^(1<<i)) for i in range(4) if (b[i] if j>>i&1 else a[i]))
adj=[]
for i in range(8):
    v=((1<<i)|(1<<(i+1)))&255
    adj.append([cliff(v,j) for j in range(16)])
def image(perm,side):
    if side=="natural":
        return [((1<<perm[j])^(1<<perm[8]))&255 for j in range(8)],qnat
    masks=[i for i in range(16) if par(i)==side]
    work=list(range(9)); word=[]
    for i,a in enumerate(perm):
        j=work.index(a)
        while j>i:
            work[j-1],work[j]=work[j],work[j-1]
            word.append(j-1);j-=1
    cols=[]
    for j in masks:
        y=1<<j
        for s in word: y=lin(adj[s],y)
        assert not y & ~sum(1<<j for j in masks)
        cols.append(sum(((y>>j)&1)<<i for i,j in enumerate(masks)))
    return cols,lambda x:sum((x>>i&1)*(x>>masks.index(15-j)&1) for i,j in enumerate(masks) if j<8)%2

def local(cols,q,m):
    A=[lin(cols,v) for v in range(256)]
    assert len(set(A))==256 and all(q(A[v])==q(v) for v in range(256))
    b=[1<<i if q(1<<i) else 0 for i in range(8)]
    for i in range(8):
        for j in range(i+1,8):
            b[i]|=pol(q,1<<i,1<<j)<<j
    B=[lin(b,v) for v in range(256)]
    def f(x,y): return par(B[x]&y)
    bends=[sum((f(cols[i],cols[j])^f(1<<i,1<<j))<<j for j in range(i+1,8)) for i in range(8)]
    h=[sum(par(bends[i]&v) for i in range(8) if v>>i&1)%2 for v in range(256)]
    if m%2:
        fixed=[v for v in range(256) if A[v]==v]
        # An odd-order lift acts trivially on the center; both lifts
        # of every fixed vector are fixed (coprime action).
        sing=sum(v!=0 and not q(v) for v in fixed)
        e=F(2*len(fixed)-2*sing-1,2*len(fixed))
        odd=F(1,2*len(fixed)*(1+2*sing))
        return e,e,odd
    def accum(v):
        x=v;s=0
        for _ in range(m): s^=h[x];x=A[x]
        assert x==v
        return s
    mask=sum(accum(1<<i)<<i for i in range(8))
    w=next(w for w in range(256) if all(pol(q,w,1<<i)==(mask>>i&1) for i in range(8)))
    counts=[0,0]
    for v in range(256):
        x=v; s=z=bend=0
        for _ in range(m):
            s^=bend^f(z,x);z^=x
            bend^=h[x];x=A[x]
        s^=f(z,w);z^=w
        for sign in range(2):
            counts[sign]+=bool(q(z) or (not z and (s^sign)))
    return min(F(i,256) for i in counts),max(F(i,256) for i in counts),F(0)

for side in ("natural",0,1):
    evenlo=evenhi=oddhi=F(0)
    print("Th H/E module",side)
    for typ in parts(9):
        if (9-len(typ))%2: continue
        m=lcm(*typ); perm=[]; z=prod(k**a*factorial(a) for k,a in Counter(typ).items())
        for k in typ:
            i=len(perm);perm+=list(range(i+1,i+k))+[i]
        reps=[perm]
        if all(i%2 for i in typ) and len(typ)==len(set(typ)):
            sw=[1,0,2,3,4,5,6,7,8]
            reps.append([sw[perm[sw[j]]] for j in range(9)])
        for p in reps:
            lo,hi,o=local(*image(p,side),m)
            wt=F(2,z*len(reps))
            evenlo+=wt*lo;evenhi+=wt*hi;oddhi+=wt*o
            print(typ,"even range",lo,hi,"odd fixed upper",o)
    print("Th",side,"even mass in",evenlo,evenhi,"odd fixed <=",oddhi,
          "delta >=",1-evenhi-oddhi,"target",F(89,325))
```
