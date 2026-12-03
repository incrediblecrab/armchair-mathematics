```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

encoded = """c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gs=np.frombuffer(zlib.decompress(b85decode(encoded)),dtype="<u2").reshape(-1,275)
G=PermutationGroup([Permutation(g.tolist()) for g in gs])
S=G.order()
assert S==898128000
mc=[(1,275,898128000),(2,35,40320),(3,5,58320),(3,14,1944),(4,7,192),
    (5,5,100),(5,0,3000),(6,5,720),(6,2,72),(7,2,42),(8,1,32),
    (9,2,81),(10,0,120),(11,0,55),(12,1,48),(14,0,42),(15,0,120),(30,0,120)]
def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))
weights={(m,f):S//N*phi(m) for m,f,N in mc}
assert sum(weights.values())==S

t=np.array((G.coset_unrank(695881948)**6).array_form,dtype="<u2")
gi=[np.argsort(g) for g in gs]
invs=[t]
seen={t.tobytes()}
for v in invs:
    for s,si in zip(gs,gi):
        u=s[v[si]]
        if u.tobytes() not in seen:
            seen.add(u.tobytes())
            invs.append(u)
assert len(invs)==22275

def order(p):
    seen=bytearray(len(p))
    m=1
    for i in range(len(p)):
        if not seen[i]:
            j,k=i,0
            while not seen[j]:
                seen[j]=1
                j,k=p[j],k+1
            m=lcm(m,k)
    return m

def orbits(x,t):
    seen=bytearray(275)
    out=[]
    for i in range(275):
        if not seen[i]:
            q=[i]
            seen[i]=1
            for j in q:
                for k in (x[j],t[j]):
                    if not seen[k]:
                        seen[k]=1
                        q.append(k)
            out.append(len(q))
    return sorted(out)

def certificate(H):
    hist=Counter()
    for p in H.generate_schreier_sims(af=True):
        key=order(p),sum(i==j for i,j in enumerate(p))
        assert key in weights
        hist[key]+=1
    idx=S//H.order()
    assert sum(hist.values())==H.order()
    assert all(idx*hist[key]%w==0 for key,w in weights.items())
    missing=[r for r in mc if not hist[r[:2]]]
    d=sum(weights[r[:2]] for r in missing)
    print("omitted (order,275-fixed,N)",missing,"D",d,"delta",Fraction(d,S),
          "325D-89|McL|",325*d-89*S,flush=True)

for rank,targets in [(623026802,{126000:1}),(192330646,{7920:1,443520:2})]:
    x=G.coset_unrank(rank)
    X=x.array_form
    found={s:[] for s in targets}
    spectra={126000:{1,2,3,4,5,6,7,8,10},7920:{1,2,3,4,5,6,8,11},
             443520:{1,2,3,4,5,6,7,8,11}}
    # Conjugating t by a power of x does not change <x,t>.
    Xi=np.argsort(X)
    XA=np.asarray(X,dtype="<u2")
    used=set()
    for i,t in enumerate(invs):
        if t.tobytes() in used:
            continue
        v=t
        while v.tobytes() not in used:
            used.add(v.tobytes())
            v=XA[v[Xi]]
        T=t.tolist()
        parts=orbits(X,T)
        compatible=[s for s in targets if len(found[s])<targets[s]
                    and all(s%k==0 for k in parts)]
        if not compatible:
            continue
        for k in (1,2,3):
            u=(x**k).array_form
            m=order([T[j] for j in u])
            compatible=[s for s in compatible if m in spectra[s]]
            if not compatible:
                break
        if not compatible:
            continue
        tp=Permutation(T)
        if any(H.contains(tp) for s in compatible for H in found[s]):
            continue
        H=PermutationGroup(x,tp)
        s=H.order()
        if s not in compatible:
            continue
        found[s].append(H)
        print("McL embedded H |H|",s,"index",S//s,"graph orbits",parts,
              "Schreier rank of x",rank,"involution BFS index (zero-based)",i,flush=True)
        certificate(H)
        if all(len(found[s])==targets[s] for s in targets):
            break
    print("distinct subgroups found over fixed x",
          {s:len(hs) for s,hs in found.items()},flush=True)
```
