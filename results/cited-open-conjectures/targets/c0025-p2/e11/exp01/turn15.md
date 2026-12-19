```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))

# The two McL orbits on unordered graph-vertex pairs include the
# index-22275 pair stabilizer, distinct from the involution construction.
s="""c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gens=np.frombuffer(zlib.decompress(b85decode(s)),dtype="<u2").reshape(-1,275).tolist()
G=PermutationGroup([Permutation(g) for g in gens])
S=G.order()
mc=[(1,275,S,0,0),(2,35,40320,695881948,6),(3,5,58320,695881948,4),
    (3,14,1944,585061469,2),(4,7,192,695881948,3),(5,5,100,270889412,1),
    (5,0,3000,77314310,2),(6,5,720,695881948,2),(6,2,72,585061469,1),
    (7,2,42,623026802,1),(8,1,32,775539011,1),(9,2,81,460614407,1),
    (10,0,120,77314310,1),(11,0,55,192330646,1),(12,1,48,695881948,1),
    (14,0,42,715857401,1),(15,0,120,772896082,1),(30,0,120,666989376,1)]
weights=[S//N*phi(m) for m,f,N,r,k in mc]
assert S==898128000 and sum(weights)==S
mc_reps=[]
for m,f,N,r,k in mc:
    p=G.coset_unrank(r)**k
    assert p.order()==m and sum(i==j for i,j in enumerate(p.array_form))==f
    mc_reps.append(p.array_form)
todo={(i,j) for i in range(275) for j in range(i+1,275)}
degrees=[]
while todo:
    root=min(todo)
    queue=[root]
    todo.remove(root)
    for i,j in queue:
        for p in gens:
            z=tuple(sorted((p[i],p[j])))
            if z in todo:
                todo.remove(z)
                queue.append(z)
    fix=[sum((p[i]==i and p[j]==j) or (p[i]==j and p[j]==i) for i,j in queue)
         for p in mc_reps]
    degree=len(queue)
    degrees.append(degree)
    assert fix[0]==degree and sum(w*f for w,f in zip(weights,fix))==S
    missing=[i for i,f in enumerate(fix) if not f]
    D=sum(weights[i] for i in missing)
    print("McL pair orbit",root,"index",degree,"omitted (order,275-fixed,N)",
          [mc[i][:3] for i in missing],"D",D,"delta",Fraction(D,S),
          "margin",325*D-89*S,flush=True)
assert sorted(degrees)==[15400,22275]

# All embeddings of M11 can be tested over a single Sylow 11-subgroup:
# first verify that an 11-generator and an involution generate abstract M11,
# then try every HS involution up to conjugation by the fixed 11-generator.
c=Permutation(list(range(1,11))+[0])
d=Permutation([[2,6,10,7],[3,9,4,5]],size=11)
M=PermutationGroup(c,d)
assert M.order()==7920
for t0 in M.generate_schreier_sims():
    if t0.order()==2 and PermutationGroup(c,t0).order()==7920:
        print("M11 generation witness:",c.cyclic_form,t0.cyclic_form,flush=True)
        break
else:
    raise AssertionError("M11 generation witness not found")

a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
hs=[(1,S,0,0),(6,72,3238562,1),(3,720,3238562,2),(2,2880,3238562,3),
    (8,64,25486313,1),(4,512,25486313,2),(2,7680,21024462,10),
    (20,80,21024462,1),(10,80,21024462,2),(5,2000,21024462,4),(4,7680,21024462,5),
    (7,42,25177905,1),(8,64,23180318,1),(4,128,23180318,2),(10,80,16378109,1),
    (5,1200,12276101,3),(8,64,37078581,1),(5,100,35656519,1),(15,120,12276101,1),
    (11,55,24238828,1),(12,48,23099679,1),(6,48,23099679,2)]
reps=[bytes((G.coset_unrank(r)**k).array_form) for m,N,r,k in hs]
weights=[S//N*phi(m) for m,N,r,k in hs]
assert S==44352000 and sum(weights)==S
I=bytes(range(100))
def tab(p):
    return p.ljust(256,b'\0')
def conj(p):
    pi=bytearray(100)
    for i,j in enumerate(p):
        pi[j]=i
    pi,pt=bytes(pi),tab(p)
    return lambda v:pi.translate(tab(v)).translate(pt)
def order(p):
    seen=bytearray(100)
    m=1
    for i in range(100):
        if not seen[i]:
            j,k=i,0
            while not seen[j]:
                seen[j]=1
                j,k=p[j],k+1
            m=lcm(m,k)
    return m

x=reps[19]
xp=Permutation(list(x))
cx=conj(x)
xpow=[bytes((xp**k).array_form) for k in (1,2,3,4,5)]
gens=[tab(bytes(g)) for g in (a,b)]
cg=[conj(bytes(g)) for g in (a,b)]
invs=[reps[3],reps[6]]
seen=set(invs)
for u in invs:
    for fn in cg:
        v=fn(u)
        if v not in seen:
            seen.add(v)
            invs.append(v)
assert len(invs)==21175
spectrum={1,2,3,4,5,6,8,11}
found=[]
classes=Counter()
for i,t in enumerate(invs):
    if t not in seen:
        continue
    v=t
    while v in seen:
        seen.remove(v)
        v=cx(v)
    tt=tab(t)
    if any(order(q.translate(tt)) not in spectrum for q in xpow):
        continue
    tp=Permutation(list(t))
    if any(H.contains(tp) for H in found):
        continue
    H=PermutationGroup(xp,tp)
    size=H.order()
    classes[size]+=1
    if size!=7920:
        continue
    found.append(H)
    for block in sorted(H.orbits(),key=len):
        if len(block)==100:
            continue
        root=bytes(sorted(block))
        orb=[root]
        used={root}
        for B in orb:
            for g in gens:
                C=bytes(sorted(B.translate(g)))
                if C not in used:
                    used.add(C)
                    orb.append(C)
        if len(orb)==S//size:
            break
    else:
        raise AssertionError("no subset orbit certifying stabilizer")
    fix=[sum(bytes(sorted(B.translate(tab(p))))==B for B in orb) for p in reps]
    assert sum(w*f for w,f in zip(weights,fix))==S
    missing=[j for j,f in enumerate(fix) if not f]
    D=sum(weights[j] for j in missing)
    print("HS subgroup over fixed 11: involution BFS index",i,"H-orbits",
          sorted(map(len,H.orbits())),"index",len(orb),"omitted HS class IDs",
          [j+1 for j in missing],"D",D,"delta",Fraction(D,S),
          "margin",325*D-89*S,flush=True)
assert not seen
print("Exhaustive HS search over fixed Sylow 11: distinct order-7920 subgroups",
      len(found),"orders after word filters and duplicate elimination",sorted(classes.items()))
```
