```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from random import Random
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Sharpen the two all-action exclusions to exact minima. For McL the
# only loose branch is 7 absent, 11 present. Test the distinguished
# cyclic 3-class against a fixed Sylow 11-subgroup.
s="""c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gs=np.frombuffer(zlib.decompress(b85decode(s)),dtype="<u2").reshape(-1,275)
G=PermutationGroup([Permutation(g.tolist()) for g in gs])
assert G.order()==898128000
def arr(p):
    return np.array(p.array_form,dtype="<u2")
def line3(y):
    return min(y.tobytes(),y[y].tobytes())
z=arr(G.coset_unrank(695881948)**4)
xp=G.coset_unrank(192330646)
assert xp.order()==11
X=[arr(xp**j) for j in range(11)]
xi=np.argsort(X[1])
root=line3(z)
queue=[root]
left={root}
gi=[np.argsort(g) for g in gs]
for v in queue:
    y=np.frombuffer(v,dtype="<u2")
    for g,h in zip(gs,gi):
        u=line3(g[y[h]])
        if u not in left:
            left.add(u)
            queue.append(u)
assert len(queue)==15400
rng=Random(22419)
count=Counter()
norb=0
while left:
    key=left.pop()
    orb=[key]
    for v in orb:
        y=np.frombuffer(v,dtype="<u2")
        u=line3(X[1][y[xi]])
        if u in left:
            left.remove(u)
            orb.append(u)
    norb+=1
    y=np.frombuffer(key,dtype="<u2")
    Y=[y,y[y]]
    w=X[0]
    for _ in range(100):
        w=Y[rng.randrange(2)][X[rng.randrange(1,11)][w]]
        j=0
        for d in range(1,15):
            j=int(w[j])
            if not j:
                break
        if not j and d%7==0:
            count["7-cycle or 14-cycle word"]+=len(orb)
            break
    else:
        h=PermutationGroup(xp,Permutation(y.tolist())).order()
        count["7 divides generated order" if h%7==0 else f"exception {h}"]+=len(orb)
print("McL C11 vs distinguished C3: orbits",norb,"pair counts",dict(count),flush=True)
assert sum(count.values())==15400
if not any(k.startswith("exception") for k in count):
    print("McL if 7 absent and 11 present: orders 7,9,14,30 omitted; delta >=",
          Fraction(2,7)+Fraction(2,27)+Fraction(1,15),flush=True)

# HS: refine the branch where 7 is present and 11,20 are absent.
# Use the order-10 class consisting of squares of elements of order 20.
a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
I=bytes(range(100))
def tab(p):
    return p.ljust(256,b'\0')
def mul(p,q):
    return p.translate(tab(q))
def inv(p):
    r=bytearray(100)
    for i,j in enumerate(p):
        r[j]=i
    return bytes(r)
def conjugator(p):
    pi,pt=inv(p),tab(p)
    return lambda v:pi.translate(tab(v)).translate(pt)
def powers(p,m):
    r=[I]
    for _ in range(1,m):
        r.append(mul(r[-1],p))
    assert mul(r[-1],p)==I and len(set(r))==m
    return r
xp=G.coset_unrank(25177905)
x=bytes(xp.array_form)
X=powers(x,7)
p20=bytes(G.coset_unrank(21024462).array_form)
def has11(p):
    i=0 if p[0] else 1
    j=p[i]
    if j==i:
        return False
    for _ in range(10):
        j=p[j]
    return j==i

def find11(Y):
    for k in (1,3):
        for v in X[1:]:
            if has11(mul(v,Y[k])):
                return True
    w=I
    for _ in range(72):
        w=mul(mul(w,X[rng.randrange(1,7)]),Y[rng.randrange(1,len(Y))])
        if has11(w):
            return True
    return False

# Recover the two index-176 subgroups through x identified in turn 16.
K=[]
for _ in range(12000):
    w=bytes(G.coset_unrank(rng.randrange(S)).array_form)
    y=conjugator(w)(p20)
    if find11(powers(y,20)):
        continue
    yp=Permutation(list(y))
    if any(h.contains(yp) for h in K):
        continue
    h=PermutationGroup(xp,yp)
    if h.order()==252000:
        K.append(h)
        if len(K)==2:
            break
assert len(K)==2
print("Recovered both index-176 overgroups of C7 generated with C20.",flush=True)

images={}
for _ in range(30000):
    w=bytes(G.coset_unrank(rng.randrange(S)).array_form)
    c=conjugator(w)
    key=min(c(v) for v in X[1:])
    if key in images:
        z=mul(w,inv(images[key]))
        if conjugator(z)(x) in (X[3],X[5]):
            break
    else:
        images[key]=w
else:
    raise AssertionError("C7 normalizer not generated")
assert PermutationGroup(xp,Permutation(list(z))).order()==42

def canonical10(y):
    step=tab(mul(y,y))
    y3=y.translate(step)
    y7=y3.translate(step).translate(step)
    return min(y,y3,y7,y7.translate(step))
root=canonical10(mul(p20,p20))
queue=[root]
left={root}
gc=[conjugator(bytes(g)) for g in (a,b)]
nc=[conjugator(x),conjugator(z)]
for v in queue:
    for c in gc:
        u=canonical10(c(v))
        if u not in left:
            left.add(u)
            queue.append(u)
assert len(queue)==S//80
del queue
counts=Counter()
norb=0
while left:
    key=left.pop()
    orb=[key]
    for v in orb:
        for c in nc:
            u=canonical10(c(v))
            if u in left:
                left.remove(u)
                orb.append(u)
    assert 42%len(orb)==0
    norb+=1
    if find11(powers(key,10)):
        counts["order-11 word"]+=len(orb)
        continue
    yp=Permutation(list(key))
    h=PermutationGroup(xp,yp).order()
    if h%11==0:
        label="11 divides generated order"
    else:
        over=tuple(i+1 for i,k in enumerate(K) if k.contains(yp))
        label=(h,over)
    counts[label]+=len(orb)
print("HS C7 vs C20-square C10: orbits",norb,"pair counts",dict(counts),flush=True)
assert sum(counts.values())==554400
if all(isinstance(k,str) or (k[0] in (126000,252000) and len(k[1])==1)
       for k in counts):
    print("Every 11-free surviving pair generates an index <=2 subgroup of a "
          "rank-two point stabilizer K. Such a subgroup is transitive on the "
          "other 175 points (its equal orbit lengths cannot split 175 in two). "
          "An overgroup not fixing that point is transitive on 176 points, "
          "so has order divisible by 11.")
print("If 11 and this C10 class are absent, order 20 is absent as well:",
      "delta >=",Fraction(2,11)+Fraction(1,20)+Fraction(1,10))
```
