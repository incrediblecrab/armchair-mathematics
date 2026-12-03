```python
from base64 import b85decode
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
from random import Random
import zlib
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

encoded = """c-j@yheOR_7{&4L+i)uyH+v*2viHs=d+#mTGg~5i?@cz@GueA(3nj8Cds9+Yjz8f3?)#kcIs53yOp0M+!f-IPvF8g%=t>(Jag$l};3CCoNLi8z;42SF#hZ4lXCo!}jn!n~IV;Ie83yBSKJbZ56vl=Y<e>qp$iOn3O%dG5jz8Bh<`pg3MG`gmK|dbxj2*bri5$3@RxDyaCn!Z)vz?#RAs&l)PdS#b0v9ukdgP)gtJ%V3rtz6IT;~*z$wzaZ(j8Ybf;1+9P3-18517wV+EbAzGSiF{&T){v#B!HtnlPEh#Bd2azHy(|tfeh|_{(j=!30vD38Y~$Pzwi6(waf!rUMx%L}h&Fg`Jr}1Wx!dgivgm!bp4>%`L|Bf^;}jlAZ)Hkpqln65SYxt(l4&X_-SLojJ=~s&Iir*qgpo<sHMZaD@#x(v)$`<}_QmLojE!N_jSOl>QW;F6qoV2H?p~tc>9>UAV_|D&c_(Z!m<AjiFRy8%`#UW29#kHOWhLdXtl1JYfOH*+T_BlE@7TGLM%m#L;{wD_*>%G=EsG90T~kdo}e`JvJhX?jE4u_G6g7Iz!*G=;e-PpcFWnD|$m-CDdMbmY0kI>c60F3RbQ*riq%muk<ZSu##TwssDSUe&#5@y^K&x{!0Fbk}jgRG?S@W((pjKTu6{aZ+Uv9RwuAdc1tSH@p6(|21d)VojSBtTcNsjsgm_oYbE5fIQt~|q<oiF2LGK|jhBoj>dqT7*jC=IDXE=O>Z(lI$$F}8zb>oEN}#aPjFZOITFVNFSS5F5C3U0vZYl$J)J1=}OOc#OQuR@a4omb@wP{teL$#cH5}HXXiy=@7N6N+^H5sJl&q%`&?QMyq%~oeml>9WA?yWvzwW8-*$SrLqmzJ?x3yGJ0XTr432x<7OwfU*zZ`$o;EuyA;hD*<B`I#uCA@W^RYm8FQNfPv3jT_@)8q15l*(8-~<=00(+eqwxi;+?oEtwwD_eERZF8v3!<Z@cyC+)VbM0eL>tIJSr*{m<iuI3-i!vKr"""
gens = np.frombuffer(zlib.decompress(b85decode(encoded)), dtype="<u2").reshape(-1,275)
G = PermutationGroup([Permutation(p.tolist()) for p in gens])
size = G.order()
assert size == 898128000
n = G.degree
I = np.arange(n, dtype=np.int16)

def cycles(x):
    seen = set()
    out = []
    for a in range(n):
        if a not in seen:
            j, c = a, []
            while j not in seen:
                c.append(j)
                seen.add(j)
                j = int(x[j])
            out.append(c)
    return sorted(out, key=lambda c: -len(c))

def power(cs, k):
    y = I.copy()
    for c in cs:
        j = k % len(c)
        y[c] = c[j:] + c[:j]
    return y

def chain(cs):
    pts = sum(cs, [])
    base, sg = G.schreier_sims_incremental(base=pts[:8])
    gs = [np.array(s.array_form, dtype=np.int16) for s in sg]
    prev = {v:c[j-1] for c in cs for j,v in enumerate(c)}
    lens = {v:len(c) for c in cs for v in c}
    fixed, layers = set(), []
    for a in base:
        tr, orb = {a:I}, [a]
        for b in orb:
            for s in gs:
                z = int(s[b])
                if z not in tr:
                    tr[z] = s[tr[b]]
                    orb.append(z)
        layers.append((a,prev[a] if prev[a] in fixed else None,lens[a],
                       np.array(orb),np.array([tr[z] for z in orb])))
        fixed.add(a)
        gs = [s for s in gs if s[a]==a]
    assert prod(len(z) for _,_,_,z,_ in layers)==size
    return layers

def transport(row, y, cs, first):
    x, layers = row["x"],row["chain"]
    lens = I.copy()
    for c in cs:
        lens[c] = len(c)
    def walk(i,R):
        if i==len(layers):
            good = np.all(R[:,x]==y[R],axis=1)
            return int(np.any(good) if first else np.count_nonzero(good))
        a, prv, length, orb, tr = layers[i]
        dest = R[:,orb]
        ok = (lens[dest]==length if prv is None else dest==y[R[:,prv,None]])
        rows,cols = np.nonzero(ok)
        count = 0
        for start in range(0,len(rows),512):
            ix,jx = rows[start:start+512],cols[start:start+512]
            ans = walk(i+1,R[ix[:,None],tr[jx]])
            if first and ans:
                return 1
            count += ans
        return count
    return walk(0,I[None,:])

rows = []
total = 0
def accept(x, rank, k):
    global total
    cs = cycles(x)
    shape = tuple(sorted(Counter(map(len,cs)).items()))
    m = lcm(*(len(c) for c in cs))
    units = [u for u in range(1,m+1) if gcd(u,m)==1]
    for r in rows:
        if r["shape"] == shape and (m==1 or any(
                transport(r,power(cs,u),cs,True) for u in r["unit_reps"])):
            return
    row = dict(shape=shape,x=x,m=m)
    if m==1:
        C,N,aut = size,size,[1]
        reps = [1]
    else:
        row["chain"] = chain(cs)
        C = transport(row,x,cs,False)
        assert C and size%C==0
        aut = [u for u in units if u==1 or transport(row,power(cs,u),cs,True)]
        assert {u*v%m for u in aut for v in aut}==set(aut)
        N = C*len(aut)
        reps,todo = [],set(units)
        while todo:
            u = min(todo)
            reps.append(u)
            todo -= {u*v%m for v in aut}
    assert size%N==0
    mass = size//N*len(units)
    row.update(C=C,N=N,unit_reps=reps,mass=mass)
    total += mass
    rows.append(row)
    assert total<=size
    print("McL cyclic",len(rows),"order,C,N,count",m,C,N,mass,
          "rank,power",rank,k,"cycles",shape,"unaccounted",size-total,flush=True)

accept(I,0,0)
rng = Random(22405)
for _ in range(10000):
    rank = rng.randrange(size)
    cs = cycles(G.coset_unrank(rank).array_form)
    m = lcm(*(len(c) for c in cs))
    for k in range(1,m):
        if m%k==0:
            accept(power(cs,k),rank,k)
    if total==size:
        break
assert total==size
mass = Counter()
for r in rows:
    mass[r["m"]] += r["mass"]
print("Exact McL order masses",[(k,str(Fraction(v,size))) for k,v in sorted(mass.items())])
for label, omitted in [
    ("7 does not divide |H|", {m for m in mass if m%7==0}),
    ("11 does not divide |H|; H lacks 9 and 30", {9,11,30}),
    ("H <= M22 or M11", mass.keys()-{1,2,3,4,5,6,7,8,11}),
]:
    d = sum(mass[m] for m in omitted)
    print(label, "omitted",sorted(omitted),"D >=",d,"delta >=",Fraction(d,size),
          "margin >=",325*d-89*size)
```
