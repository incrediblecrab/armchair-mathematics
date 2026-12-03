```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

s="""c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gs=np.frombuffer(zlib.decompress(b85decode(s)),dtype="<u2").reshape(-1,275)
G=PermutationGroup([Permutation(g.tolist()) for g in gs])
S=G.order()
assert S==898128000
I=np.arange(275,dtype="<u2")
gi=[np.argsort(g) for g in gs]
def arr(p):
    return np.array(p.array_form,dtype="<u2")
def subgroup3(u):
    return min(u.tobytes(),u[u].tobytes())
def orbit(root,canonical):
    head=canonical(root)
    out=[head]
    seen={head}
    for v in out:
        y=np.frombuffer(v,dtype="<u2")
        for g,h in zip(gs,gi):
            z=canonical(g[y[h]])
            if z not in seen:
                seen.add(z)
                out.append(z)
    return out

xp=G.coset_unrank(715857401)
assert xp.order()==14
X=[arr(xp**j) for j in range(14)]
x,t=X[1],X[7]
xi=np.argsort(x)
invs=orbit(t,lambda u:u.tobytes())
assert len(invs)==22275
T=np.frombuffer(b"".join(invs),dtype="<u2").reshape(-1,275)
z=arr(G.coset_unrank(695881948)**4)
lines=orbit(z,subgroup3)
assert len(lines)==15400 and np.count_nonzero(z==I)==5
for m,rank in [(9,460614407),(30,666989376)]:
    u=G.coset_unrank(rank)
    assert u.order()==m and np.count_nonzero(arr(u**(m//3))==I)==5

rng=Random(22418)
left=set(lines)
counts=Counter()
norb=0
while left:
    key=left.pop()
    lineorbit=[key]
    for v in lineorbit:
        y=np.frombuffer(v,dtype="<u2")
        w=subgroup3(x[y[xi]])
        if w in left:
            left.remove(w)
            lineorbit.append(w)
    assert 14%len(lineorbit)==0
    norb+=1
    y=np.frombuffer(key,dtype="<u2")
    if np.array_equal(t[y],y[t]):
        # These conjugates all belong to the normal subgroup generated
        # by the 3-lines of this type in any H containing x and y.
        candidates=T
        u=y
        for _ in range(7):
            candidates=candidates[np.all(candidates[:,u]==u[candidates],axis=1)]
            u=x[u[xi]]
        assert len(candidates)==1 and np.array_equal(candidates[0],t)
        counts["commute; common centralizing involution uniquely t"]+=len(lineorbit)
    else:
        yy=y[y]
        w=I
        for _ in range(150):
            w=(y if rng.randrange(2) else yy)[X[rng.randrange(1,14)][w]]
            j=int(w[0])
            if not j:
                continue
            for _ in range(10):
                j=int(w[j])
            if not j:
                break  # point 0 has orbit length 11
        else:
            assert PermutationGroup(xp,Permutation(y.tolist())).order()%11==0
            counts["exact subgroup order divisible by 11"]+=len(lineorbit)
            continue
        counts["explicit word with 11-cycle"]+=len(lineorbit)
assert sum(counts.values())==15400
print("McL cyclic 14 against all 15400 distinguished cyclic 3 subgroups:",
      norb,"orbits;",dict(counts),flush=True)

# When 7 and 11 divide |H|, their lines force 5: otherwise
# N_H(C11)=11, so order 11 alone accounts for 10/11 of H. The
# single H-class of any cyclic 7 already accounts for at least 6/42.
print("If 7,11 divide |H| but 5 does not, disjoint element fractions sum to >=",
      Fraction(10,11)+Fraction(6,42))
rows=[(1,S),(2,40320),(3,58320),(3,1944),(4,192),(5,100),(5,3000),
      (6,720),(6,72),(7,42),(8,32),(9,81),(10,120),(11,55),(12,48),
      (14,42),(15,120),(30,120)]
for label,pred in [
    ("no 7",lambda m:m%7==0),
    ("no 2",lambda m:m%2==0),
    ("no 3",lambda m:m%3==0),
    ("no 11 or 14",lambda m:m in (11,14)),
    ("no 11 or distinguished 3: omit at least 9,11,30",lambda m:m in (9,11,30)),
]:
    d=sum(S//N*sum(gcd(j,m)==1 for j in range(1,m+1)) for m,N in rows if pred(m))
    print(label,"D >=",d,"delta >=",Fraction(d,S),"margin >=",325*d-89*S)
print("If H contains 14 and a distinguished 3-line but lacks 11, all such lines",
      "in H centralize t. Their normal closure in H therefore has exactly one",
      "centralizing involution, t, forcing H <= C_McL(t).")
```
