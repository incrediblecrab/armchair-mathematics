```python
from base64 import b85decode
from fractions import Fraction
from math import gcd, lcm
from random import Random
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

encoded = """c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gs = list(np.frombuffer(zlib.decompress(b85decode(encoded)), dtype="<u2").reshape(-1,275))
G = PermutationGroup([Permutation(g.tolist()) for g in gs])
S = G.order()
assert S == 898128000
I = np.arange(275,dtype="<u2")
rng = Random(22410)
def pw(x,k):
    r = np.arange(len(x),dtype=x.dtype)
    while k:
        if k&1:
            r = x[r]
        x = x[x]
        k >>= 1
    return r
def order(x):
    seen=set()
    ans=1
    for i in range(len(x)):
        if i not in seen:
            j,k=i,0
            while j not in seen:
                seen.add(j)
                j,k=int(x[j]),k+1
            ans=lcm(ans,k)
    return ans

x=I
while True:
    x=gs[rng.randrange(len(gs))][x]
    m=order(x)
    if m%2==0:
        t=pw(x,m//2)
        break

# Label every involution by its actual 275-point permutation.
invs=[t]
labels={t.tobytes():0}
trans=[[] for g in gs]
ginv=[np.argsort(g) for g in gs]
for x in invs:
    for s,(g,gi) in enumerate(zip(gs,ginv)):
        y=g[x[gi]]
        key=y.tobytes()
        if key not in labels:
            labels[key]=len(invs)
            invs.append(y)
        trans[s].append(labels[key])
assert len(invs)==22275 and all(len(set(a))==22275 for a in trans)
central=[i for i,x in enumerate(invs) if np.array_equal(t[x],x[t])]
elts=[I]+[invs[i] for i in central]
local={x.tobytes():i for i,x in enumerate(elts)}
mul=[[local.get(x[y].tobytes(),-1) for y in elts] for x in elts]
V={tuple(sorted((0,local[t.tobytes()])))}
for dim in (2,3,4):
    larger=set()
    for A in V:
        for j in range(1,len(elts)):
            if j in A:
                continue
            coset=[mul[i][j] for i in A]
            if -1 not in coset:
                B=tuple(sorted(A+tuple(coset)))
                assert len(set(B))==2**dim
                larger.add(B)
    V=larger
    print("Elementary abelian subgroups containing t: rank",dim,"count",len(V),flush=True)

remaining={tuple(sorted(central[i-1] for i in A if i)) for A in V}
models=[]
while remaining:
    A=min(remaining)
    orb=[A]
    index={A:0}
    maps=[[] for g in gs]
    for B in orb:
        for j,p in enumerate(trans):
            C=tuple(sorted(p[i] for i in B))
            if C not in index:
                index[C]=len(orb)
                orb.append(C)
            maps[j].append(index[C])
    meets=remaining.intersection(index)
    remaining-=meets
    deg=len(orb)
    assert S%deg==0 and len(meets)*22275==15*deg
    assert all(len(set(a))==deg for a in maps)
    print("McL orbit of elementary abelian 16-subgroups: degree",deg,
          "normalizer order",S//deg,"through t",len(meets),flush=True)
    models.append([np.array(p,dtype=np.int32) for p in maps])

# Compute simultaneous fixed-point counts on these set-orbits. The
# (order, number of fixed graph vertices) keys distinguish all 18 parent
# cyclic classes, independently of generator or power choices.
rows=[(1,275,898128000),(2,35,40320),(3,5,58320),(3,14,1944),(4,7,192),
      (5,5,100),(5,0,3000),(6,5,720),(6,2,72),(7,2,42),(8,1,32),
      (9,2,81),(10,0,120),(11,0,55),(12,1,48),(14,0,42),(15,0,120),
      (30,0,120)]
def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))
mass={(m,f):S//N*phi(m) for m,f,N in rows}
assert sum(mass.values())==S
ids=[np.arange(len(model[0]),dtype=np.int32) for model in models]
fixed={(1,275):[len(v) for v in ids]}
x=I.copy()
ys=ids[:]
for _ in range(6000):
    j=rng.randrange(len(gs))
    x=gs[j][x]
    ys=[model[j][y] for model,y in zip(models,ys)]
    m=order(x)
    for k in range(1,m):
        if m%k:
            continue
        key=(m//k,int(np.count_nonzero(pw(x,k)==I)))
        assert key in mass
        if key not in fixed:
            fixed[key]=[int(np.count_nonzero(pw(y,k)==v)) for y,v in zip(ys,ids)]
    if fixed.keys()==mass.keys():
        break
assert fixed.keys()==mass.keys()
for j,v in enumerate(ids):
    assert sum(w*fixed[key][j] for key,w in mass.items())==S
    omitted=[r for r in rows if fixed[r[:2]][j]==0]
    D=sum(mass[r[:2]] for r in omitted)
    print("McL / N(2^4) orbit",j+1,"degree",len(v),
          "omitted (order, fixed vertices, normalizer)",omitted,
          "D",D,"delta",Fraction(D,S),"325D-89|McL|",325*D-89*S)
```
