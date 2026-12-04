```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, gcd, prod
from time import monotonic
import base64, zlib
import numpy as np

def unpack(s,dtype):
    return np.frombuffer(zlib.decompress(base64.b85decode(s)),dtype=dtype)
W=unpack("""c-p0qX;&gS6o%i_k`z_dcC$$fxB!YfC<;_*(c`YrJ#MYI6!QOn#@x!8_QQ-GNlbE|Joml90|K8}>=PTtCpOGaY*?25fo<y_aISwKg#LlU9PL8NNNE>b=4ux_!_zMKv~+<lmT7&_B&IB8O=%Ke>H4Zke6yMTO_NC5hMm?VGMw>@CXuBtkkuq|f{C0ak>>`_YZBAk<kOl&fqr^HllX3%_IFKUhW>9ennY0;qNqufgegjzL|HDq3$xBFqtd!D=gu)ItsC?1JfqUOv9Mstqa&zPxI8+7YL&~QBdFE5JUW8KMJ|tyV98(d8P$@8q3+jxgQ~7!SoW8FlWJMRu=2Xp6|3o#y=tu5sr0I{V=e30Yi!MSvTMqY^(n_%XX}<TwXW>gNPG5%v0;1Z4Q0n>*0nd;rtM}ol^u<oD;lgJ++0K1(WIuyn$$Fv9a~ebwZ*n9cWO)7v7K@FHrwV-W?R|ODmc8wTHGnLlpQ<8l-MzLM5?%>?AR^1e3$KVx3H`1XlGpBW^L|f+RBbj(Gwk`BfMfq+0o5=ylZs1m+vY&f-nd|TEsxLK^P=S(gey4_R7gNB=;0M?3a^mO71Imh$24{K2eZFYAt#_zi0bIo1~}K;>YX{hl>4sEA{y6KT9RR!NQk?1M6VHlq6S3a9GV(5BXu$kR(?~a8$`uj`&f9Ns=ohIId1tkNI)clq6S3a8k)vPWVa1kR(?~a9WwJobuC(DM_x7;H;LZo$<38lO$J2aK4yXJm=?&Op;t7!A1STPf=YMRP_|q#l#u<^}g>>^$n`JN7bJ=!(dRRBP0hxaxiI#pDTa1@oGOOOz~^w&o*D}*MuqlesfJ0<FYZAyL2zbT;r0F3-TQKL^-aS^SLYcO3XK}7`Y(Nkx!K4x;0z4cCPts>za{s@&frpIc|cR@HV(j7@AZ!<Oy#knBX={#z}J%m{c@Qo`ts)Oz``6O&<O~`FMo8y}R<=o>!K)aVKw2W_KUXa33v4C7&qniDpC;%fu4p_a96#jOtO*CyF7_h=`(2EK)xFV2X#{Qg6m5+7Cq5Bic*E8Ok3%nBtLE`O#1C_~@5q>&uKn*}ne-Plw&=Q~s&y9X@gC##6N`-IF=_yKnG()~-Ego@?&eGndYuYi;SS%*o$<gLo9iqhORU6mby8<OyRDj^dC!Vf^+pjN)XRG;ttCVKPoW6OKd>Cx0dROgwt~8D0kagO_qi@<m7vOv!yAIVefKyzvs_VL$5B$5FpH_Qyjn8rR37KOFlV%Et!f!w%(rL3!j+J}y#T?@&I*Kdw)J9{""","u1").reshape(95,61).tolist()
fus=unpack("""c-qs{P*YWKP>}bRmy?eOiS@FwmJtls(G=$A6BH1ZROgBF@U#sJwNX`5=i$`n;^5NMF*Y{i=H%q$X60oO5R_mQ5s{K+XJTYzWMXCj0OcYI0R""","u1").tolist()
ch=unpack("""c-l2jF%H5o5OWe}D1}x+umBPZhzT(<voQAyeFy_1Ps;1);mf6soLp?5b4~9yB(zArM_TtdK;(-(UhaXxiA0QYLWL_mPo6tOIQ%5gS7VME9u4^w>yC9teoOsGoXK6N-Pn7l@*$Sw0)4SS>zX|qEC8Mg%~n^FRmTNl6s-d5ko(N1n2}dRvO0&&qE4OD-tfg!aYxBSu0Rd29OUU@?zLI$P2EK_!<SB%waJ6R+TE8-yHB5KQzrO7e~s8jGX""","<i2").reshape(95,2).tolist()
floorC=[4089470473293004800,318504960,73574645760,129123503308800,944784,37791360,1632586752,13756055040,36864,92160,331776,5806080,25200,34992,1296,3888,5184,15552,62208,10368,41472,373248,5038848,248832,279936,155520,622080,39191040,840,384,384,384,162,5832,5832,17496,1458,240,240,1200,44,144,288,72,432,864,3456,1152,216,288,1152,576,3456,2592,8640,2592,78,78,56,84,360,90,16,17,54,216,216,324,216,648,216,54,40,120,42,44,22,11,48,48,48,26,26,27,28,60,120,30,35,36,36,39,39,42,60]
G=floorC[0]; orders=[row.index(0,1) for row in W]; mix={6,12,18,24,36}
def exact(a,b):
    q,v=divmod(a,b)
    assert v==0,(a,b,v)
    return q

# Turn 14 printed floor(G/bin_size). For the two inverse order-23
# classes the effective value is 23/2, not 11. The actual centralizer
# must be divisible by 23 and twice the printed floor is 22.
twice=[2*c+int(n==23) for c,n in zip(floorC,orders)]
size=[exact(2*G,c) for c in twice]
assert sum(size)==G
print("Corrected order-23 bin size:",size[orders.index(23)],"total:",sum(size))

orb=[tuple(sorted({W[i][k] for k in range(1,n+1) if gcd(n,k)==1}))
     for i,n in enumerate(orders)]
ors=sorted(set(orb),key=lambda o:-max(twice[i] for i in o))
rep=[o[0] for o in ors]; ri={i:j for j,o in enumerate(ors) for i in o}
r=len(rep); assert rep[0]==0 and all(orb[i]==o for o in ors for i in o)
sz=[sum(size[i] for i in o) for o in ors]
pw=[[ri[W[i][k]] for i in rep] for k in range(61)]
print("Rational rank",r,"non-singleton unit-power orbits of inverse bins:",
      [(orders[o[0]],o) for o in ors if len(o)>1],flush=True)

# Generate a lattice exclusively of rational-valued generalized characters.
# On a rational class, centralizer times indicator pairs integrally with
# every irreducible, by the algebraic-integer trace. Use twice that
# centralizer when unsure which order-22 bin is split.
bound=[max(twice[i] for i in o) if orders[o[0]] in (16,22,23)
       else max(twice[i]//2 for i in o) for o in ors]
B=[[v*int(i==j) for j in range(r)] for i,v in enumerate(bound)]
def bez(a,b):
    x,y=1,0
    while b:
        q,a,b=a//b,b,a%b; x,y=y,x-q*y
    return a,x
def add(vec):
    v=[x%b for x,b in zip(vec,bound)]
    for i in range(r):
        if not v[i]: continue
        row=B[i]; a=row[i]; q,b=divmod(v[i],a)
        if q:
            v[i:]=[(x-q*y)%m for x,y,m in zip(v[i:],row[i:],bound[i:])]
        if not b: continue
        d,u=bez(a,b); w=(d-u*a)//b
        A=row[i+1:]; V=v[i+1:]; mod=bound[i+1:]
        row[i:]=[d]+[(u*x+w*y)%z for x,y,z in zip(A,V,mod)]
        v[i:]=[0]+[((a//d)*y-(b//d)*x)%z for x,y,z in zip(A,V,mod)]
def restrict(v):
    assert all(len({v[i] for i in o})==1 for o in ors)
    return [v[i] for i in rep]
def mul(a,b): return [x*y for x,y in zip(a,b)]
def ad(a,k): return [a[i] for i in pw[k]]
def inn(a,b): return exact(sum(x*y*s for x,y,s in zip(a,b,sz)),G)
def wedges(a,K):
    L=[[1]*r]
    for n in range(1,K+1):
        terms=[mul(ad(a,k),L[n-k]) for k in range(1,n+1)]
        L.append([exact(sum((-1)**j*t for j,t in enumerate(col)),n)
                  for col in zip(*terms)])
        yield L[-1]

for i in rep:
    n=orders[i]; cnt=Counter(W[i][:n])
    add(restrict([exact(c*cnt[j],2*n) for j,c in enumerate(twice)]))
def parts(n,cap=12):
    if not n: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu
P=list(parts(12))
z=[prod(k**v*factorial(v) for k,v in Counter(mu).items()) for mu in P]
@cache
def mn(beta,mu):
    if not mu: return int(beta==tuple(range(11,-1,-1)))
    k=mu[0]; tot=0
    for b in beta:
        a=b-k
        if a>=0 and a not in beta:
            nxt=tuple(sorted((set(beta)-{b})|{a},reverse=True))
            tot+=(-1)**sum(a<x<b for x in beta)*mn(nxt,mu[1:])
    return tot
for lam in P:
    beta=tuple(11-i+(lam[i] if i<len(lam) else 0) for i in range(12))
    v=[Fraction(0)]*95
    for j,c,mu in zip(fus,z,P): v[j]+=Fraction(twice[j]*mn(beta,mu),2*c)
    assert all(a.denominator==1 for a in v)
    add(restrict(list(map(int,v))))
small=[[1]*r]+[restrict([v[j] for v in ch]) for j in range(2)]
for a in small:
    add(a)
    for k in (2,3,5,7,11,13): add(ad(a,k))
    for v in wedges(a,12): add(v)

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z=int
def red():
    R=[row[:] for row in B]
    for j in reversed(range(r)):
        for k in range(j+1,r):
            q=(2*R[j][k]+R[k][k])//(2*R[k][k])
            if q: R[j]=[x-q*y for x,y in zip(R[j],R[k])]
    R.sort(key=lambda v:inn(v,v))
    L=[[Z(inn(u,v)) for v in R[:i+1]] for i,u in enumerate(R)]
    D=[]
    for k in range(r):
        dk=L[k][k]; assert dk>0
        prev=D[-1] if D else 1; D.append(dk)
        for i in range(k+1,r):
            a=L[i][k]
            for j in range(k+1,i+1): L[i][j]=(dk*L[i][j]-a*L[j][k])//prev
    k=1
    while k<r:
        for j in reversed(range(k)):
            q=(2*L[k][j]+D[j])//(2*D[j])
            if q:
                R[k]=[x-int(q)*y for x,y in zip(R[k],R[j])]
                for i in range(j): L[k][i]-=q*L[j][i]
                L[k][j]-=q*D[j]
        a=D[k-2] if k>=2 else 1; b=D[k-1]; c=D[k]; h=L[k][k-1]
        f=a*c+h*h
        if 100*f>=97*b*b:
            k+=1; continue
        R[k],R[k-1]=R[k-1],R[k]
        L[k][:k-1],L[k-1][:k-1]=L[k-1][:k-1],L[k][:k-1]
        for j in range(k+1,r):
            u,v=L[j][k-1],L[j][k]
            L[j][k-1]=(a*v+h*u)//b
            L[j][k]=(c*u-h*v)//b
        D[k-1]=f//b; k=max(1,k-1)
    return [v if v[0]>=0 else [-x for x in v] for v in R],int(D[-1])

start=monotonic()
for it in range(6):
    R,det=red(); norms=[inn(v,v) for v in R]
    print("LLL pass",it,"norms",sorted(Counter(norms).items())[:18],
          "Gram determinant",det,"seconds",round(monotonic()-start,1),flush=True)
    if sum(norms)==98 or monotonic()-start>200: break
    prev=prod(B[i][i] for i in range(r))
    for a,h in zip(R,norms):
        if h>5000: continue
        for k in (2,3,5,7,11,13,17,23): add(ad(a,k))
        for v in wedges(a,3): add(v)
    low=[a for a,h in sorted(zip(R,norms),key=lambda p:p[1]) if h<=50]
    for i,a in enumerate(low):
        for b in low[:i+1]: add(mul(a,b))
    curr=prod(B[i][i] for i in range(r))
    print("Character lattice index improvement:",prev//curr,flush=True)
    if curr==prev: break

if sum(norms)==98:
    assert all(inn(a,b)==0 for a,b in combinations(R,2))
    assert sum(exact(a[0]**2,h) for a,h in zip(R,norms))==G
    print("Certified irreducible orbit sizes:",dict(Counter(norms)))
    for i,n in enumerate(orders):
        if n not in mix: continue
        if len(orb[i])!=1:
            print("Nonrational mixed source, not claimed",i); continue
        a=ri[i]; vals=[]
        for k in range(1,n):
            j=W[i][k]; b=ri[j]
            assert len(orb[j])==1 and orders[j] not in (16,22,23)
            v=Fraction(4*G,twice[i]**2)*sum(
                Fraction(x[a]**2*x[b],h*x[0]) for x,h in zip(R,norms))
            assert v.denominator==1 and v>=0
            vals.append(int(v))
        assert vals[1]>0
        print("order/profile",n,orders[:i].count(n)+1,"k_G(s^2)",vals[1],
              "zero exponents",[k for k,v in enumerate(vals,1) if v==0])
else:
    # Preserve the reduced lattice in printed output, not a sandbox file.
    import json
    payload=zlib.compress(json.dumps(R,separators=(",",":")).encode(),9)
    print("Incomplete basis; no new ambient counts claimed. Checkpoint (base85):",
          base64.b85encode(payload).decode())
```
