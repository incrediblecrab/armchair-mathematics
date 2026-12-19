```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from random import Random
import zlib
import numpy as np
import networkx as nx
from sympy.combinatorics import Permutation, PermutationGroup

encoded = """c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
n = 275
gs = np.frombuffer(zlib.decompress(b85decode(encoded)), dtype="<u2").reshape(-1,n)
perm = lambda x: Permutation(x.tolist())
arr = lambda p: np.array(p.array_form,dtype="<u2")
G = PermutationGroup([perm(g) for g in gs])
S = G.order()
assert S==898128000
I = np.arange(n,dtype="<u2")
rng = Random(22411)
rows = [(1,275,898128000),(2,35,40320),(3,5,58320),(3,14,1944),(4,7,192),
        (5,5,100),(5,0,3000),(6,5,720),(6,2,72),(7,2,42),(8,1,32),
        (9,2,81),(10,0,120),(11,0,55),(12,1,48),(14,0,42),(15,0,120),
        (30,0,120)]
mass = {(m,f):S//N*sum(gcd(k,m)==1 for k in range(1,m+1)) for m,f,N in rows}
assert sum(mass.values())==S

def full_order(p):
    seen=set()
    o=1
    for i in range(n):
        if i not in seen:
            j,k=i,0
            while j not in seen:
                seen.add(j)
                j,k=p[j],k+1
            o=lcm(o,k)
    return o

def compute(label,H,collect3=False):
    hist=Counter()
    pool=[]
    for p in H.generate_schreier_sims(af=True):
        m=full_order(p)
        key=(m,sum(i==j for i,j in enumerate(p)))
        assert key in mass
        hist[key]+=1
        if collect3 and m in (3,9):
            pool.append(np.array(p,dtype="<u2"))
    h=H.order()
    assert sum(hist.values())==h and S%h==0
    idx=S//h
    assert all(idx*hist[key]%w==0 for key,w in mass.items())
    miss=[r for r in rows if r[:2] not in hist]
    d=sum(mass[r[:2]] for r in miss)
    print(label,"|H|",h,"index",idx,"omitted (order,275-fixed,N)",miss,
          "D",d,"delta",Fraction(d,S),"margin",325*d-89*S,flush=True)
    return pool

def get_normalizing_group(initial, fingerprint, verifies, target, limit=12000):
    H=PermutationGroup([perm(p) for p in initial])
    trans={}
    for step in range(limit):
        if H.order()==target:
            return H
        w=arr(G.coset_unrank(rng.randrange(S)))
        key=fingerprint(w)
        if key not in trans:
            trans[key]=w
            continue
        z=np.argsort(trans[key]).astype("<u2")[w]
        if verifies(z):
            p=perm(z)
            if not H.contains(p):
                H=PermutationGroup(H.generators+[p])
                assert target%H.order()==0
    raise RuntimeError(("normalizer generation incomplete",H.order(),target))

for m,f,N,rank,k in [(3,5,58320,695881948,4),(5,0,3000,77314310,2)]:
    x=arr(G.coset_unrank(rank)**k)
    assert full_order(x.tolist())==m and np.count_nonzero(x==I)==f
    units=[arr(perm(x)**j) for j in range(1,m)]
    raw={v.tobytes() for v in units}
    def fingerprint(w):
        wi=np.argsort(w)
        return min(w[v[wi]].tobytes() for v in units)
    def verifies(z):
        return z[x[np.argsort(z)]].tobytes() in raw
    H=get_normalizing_group([x],fingerprint,verifies,N)
    pool=compute("McL/N(cyclic %d with %d graph fixed points)"%(m,f),H,m==3)
    if m==3:
        three_pool,center=pool,x

# Every step grows a 3-subgroup inside the known 3-local normalizer.
P={I.tobytes():I,center.tobytes():center,center[center].tobytes():center[center]}
pg=[center]
rng.shuffle(three_pool)
while len(P)<729:
    for s in three_pool:
        if s.tobytes() in P:
            continue
        si=np.argsort(s)
        if all(s[g[si]].tobytes() in P for g in pg):
            old=list(P.values())
            y=s
            while y.tobytes() not in {v.tobytes() for v in old}:
                for v in old:
                    z=y[v]
                    P[z.tobytes()]=z
                y=s[y]
            pg.append(s)
            break
    else:
        raise RuntimeError(("cannot extend 3-subgroup",len(P)))
assert len(P)==729 and (S//729)%3!=0

# Pairwise commuting order-3 lines generate an elementary abelian
# subgroup. Maximal cliques give the maximal such subgroups inside P.
lines=[v for v in P.values() if v.tobytes()<v[v].tobytes()
       and np.array_equal(v[v[v]],I)]
graph=nx.Graph()
graph.add_nodes_from(range(len(lines)))
for i,u in enumerate(lines):
    for j in range(i):
        v=lines[j]
        if np.array_equal(u[v],v[u]):
            graph.add_edge(i,j)
cliques=list(nx.find_cliques(graph))
print("Sylow 3 order",len(P),"maximal commuting line-set sizes",
      sorted(Counter(map(len,cliques)).items()),flush=True)
assert max(map(len,cliques))==40
for number,cl in enumerate(c for c in cliques if len(c)==40):
    E={I.tobytes():I}
    eg=[]
    for j in sorted(cl):
        v=lines[j]
        if v.tobytes() not in E:
            eg.append(v)
            old=list(E.values())
            for y in (v,v[v]):
                for u in old:
                    z=y[u]
                    E[z.tobytes()]=z
    assert len(E)==81 and len(eg)==4
    eg_orbits=PermutationGroup([perm(v) for v in eg]).orbits()
    parts=[np.array(sorted(block),dtype=int) for block in eg_orbits]
    def fingerprint(w):
        return tuple(sorted(np.sort(w[block]).tobytes() for block in parts))
    def verifies(z):
        zi=np.argsort(z)
        return all(z[v[zi]].tobytes() in E for v in eg)
    H=get_normalizing_group(eg,fingerprint,verifies,58320)
    # Independently certify the full normalizer: orbit the partition in
    # McL. Its stabilizer contains N_G(E) and therefore bounds it above.
    orbit=[tuple(sorted(tuple(sorted(B)) for B in eg_orbits))]
    seen={orbit[0]}
    for A in orbit:
        for g in gs:
            B=tuple(sorted(tuple(sorted(int(g[i]) for i in block)) for block in A))
            if B not in seen:
                seen.add(B)
                orbit.append(B)
        if len(orbit)>S//H.order():
            raise AssertionError("partition orbit exceeds certified upper bound")
    print("E",number+1,"partition orbit",len(orbit),"partition stabilizer",
          S//len(orbit),flush=True)
    assert len(orbit)==S//H.order()
    compute("McL/N(elementary abelian 3^4) #%d"%(number+1),H)
```
