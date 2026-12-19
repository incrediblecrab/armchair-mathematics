```python
import base64, zlib, random
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

enc = [
b"""c$@{n1Aq_!0KmX4+tz2>wr$(CZQHhO+qP}nuDjD*B_=JMMGgAW$vF(CgX2l;Buf~KvqT^bZA{=al6!{eq$RE$Sw~HWQp<m=;v0?KOM0JEkCcXT7-I=XDSNwy2FxcEuPJH@2C$PAlqMtHs7Ml1Gtd~!K;F>Szr?f+eVFS#>JrZ$rtuw(naV)wc%9fJBEO&MW@vH~+vQy28AF&(Tf#7p&=#byw>U|7!kX0`)TXLGXbnu^1}&Lv1Xt49&K@AJMafH4X4;(^jxdK$8DKoJF~?+<B{BPG=XVPDoADmuE0wuRA&OAitc>vs2`$V+a*>`yrZ6n^31cNfTGpEcp^}rSZb}j`kw7MAmb1yuU_)5V9&8||6*xgqV=>X@Ry3NY$iXJ=P?P>XVkCda;zmaK5xvZ6`cs1Tjw2o2EoNlbQ;nB&v<p?aNEU(;%aGKz7~@<<DvmOUF)SgMBdEe6suRa2G%^x1DNZDtx|HGOBLwv=KsoBUkW4P-7o&*kZQ7I9A@&B-x`3|aXBWLJNnpzRf(h0&x7lpvTgF<8?Hr@8nMq0#E|An{v|x(qtl(xc*ny08F}V3`NDG@$hJI9WD?uFXGzZy<c^>8yacIH=TG5USM0Y<q*~S)L5tsKAv835eNKZ=9h^`JMoB{Ttr-5i-Dx+B3+4i%Kb?D46*OJ=ZTq3+bIY=-gGMC8QCklm}KnxF2o`^oCInym;Wt&;fWSnEFqdCqM&NGRI&M?0537{zj{lG|rlgB+|cBpx1VkZ6rxOcJ9""",
b"""c$@{n1Aq_!0KmX4+tz2>wr$(CZQHhO+qP}nuDf--ptltm;(Lm_ieT<#JF&Px7}HXftmH8ZLHWmGju4L#HfB0CoXR{ZJCr3{r57uR=P6o{$@Cm2hv6MW2$Fi4F9abpZ;4DzM=+Tnwz0hTndN52`HAran2h;sq&IE7OA?yc%Le4-3B?#?F1nb9WHx7>K`l!`+ESM}*5^8B2u6H@+tf@HGlCsRN=ozlopVHTHc^OgM0OC0iDqM(IUQqEw$PD4G`FM^DFYs+gMGb4a#~Ty{&uq(J(*#2oAR0(3@1N{{mC9G7|NyeXBQzk%}P2M*wRdL3<W6YQ@Rnz<fb(yF`P>rH;}*><e;_>DMAS6kdd);ryk+y;Sj?5j5H3m4UOzUQKOmBK4vqPGa1NZf-~LLHn4=lct<KK(~@6AH5y^4WPR)TfJNl9JfrwSdXG}Zs^+5|>#1%Q4^Yii-lixSDC{c|aD#G=L%RBsgT!>8Gbq7qCs2~abacFpg(`NXyKBhmNSaxTygnx(xh>!(zS4|_POzr~Y{W^%x{c6YA+_yEL~Pobn!tqfJVR||M5B0?kWTgy5!gvs>bRRiw6rrd$;|*xFv!eiH#5^nLtk<^#m-KmI>T+vR8ta%CUjvxH#x*LVms34{AK|yd_!E9QOaQkP}+2~cQiSv!e`b}iWL5!66HwZMJl4BoojZ|xtitdBQA*y$1(bmf~}ObINzw~Lh5>lS<Ezp{Y+>r2h)%b6y_d9?87DM5Q&e}W(t3aY$yH$F7UC@"""]
a,b=[np.frombuffer(zlib.decompress(base64.b85decode(s)),dtype="<u2") for s in enc]
G=PermutationGroup([Permutation(p.tolist()) for p in (a,b)])
N=int(G.order())
B=np.array(G.base)
I=np.arange(416,dtype=np.uint16)
assert N==251596800
print("base, a(base), b(base):",B.tolist(),a[B].tolist(),b[B].tolist(),flush=True)
T=[[np.array(t.array_form,np.uint16) for t in level.values()]
   for level in G.basic_transversals]
split=min(range(len(T)+1),key=lambda j:max(prod(map(len,T[:j])),prod(map(len,T[j:]))))
def products(T):
    if not T:
        yield I
    else:
        for x in products(T[:-1]):
            for y in T[-1]:
                yield x[y]
L,R=[np.array(list(products(ts))) for ts in (T[:split],T[split:])]
assert len(L)*len(R)==N
Li,Ri=[np.argsort(t,axis=1).astype(np.uint16) for t in (L,R)]
print("unique factorization g=L*R:",len(L),len(R),flush=True)

# Equality on a base decides equality of group elements.  Hence counting
# L^{-1}vL = RuR^{-1} on B counts transporters t with v*t=t*u exactly.
def keys(X,XiB,u):
    v=X[np.arange(len(X))[:,None],u[XiB]]
    if len(B)>7:
        return np.ascontiguousarray(v).view(np.dtype((np.void,2*len(B)))).ravel()
    k=np.zeros(len(v),np.uint64)
    for col in v.T:
        k=(k<<9)|col
    return k
LB,RiB=L[:,B],Ri[:,B]
def matches(l,r):
    return int(np.sum(np.searchsorted(r,l,"right")-np.searchsorted(r,l,"left")))

target=F(106833,232960)
mass=F(0)
reps=defaultdict(list)
tried=Counter()
last={}
alphabet={"a":a,"b":b,"A":np.argsort(a).astype(np.uint16),
          "B":np.argsort(b).astype(np.uint16)}
def examine(p,w,cap):
    global mass
    if np.any(p==I):
        return
    seen=bytearray(416)
    t=Counter()
    for i in range(416):
        if not seen[i]:
            j,h=i,0
            while not seen[j]:
                seen[j]=1
                j=int(p[j])
                h+=1
            t[h]+=1
    o=lcm(*t)
    pk=I
    for k in range(1,o):
        pk=p[pk]
        if any(k%d==0 for d in t):
            continue
        tk=Counter()
        for d,m in t.items():
            f=gcd(d,k)
            tk[d//f]+=f*m
        typ=tuple(sorted(tk.items()))
        if tried[typ]>=cap or last.get(typ)==pk.tobytes():
            continue
        tried[typ]+=1
        last[typ]=pk.tobytes()
        lk=keys(Li,LB,pk)
        if any(matches(lk,rk)>0 for _,_,rk in reps[typ]):
            continue
        rk=np.sort(keys(R,RiB,pk))
        c=matches(lk,rk)
        assert c>0 and N%c==0 and c%(o//gcd(o,k))==0
        name=w if k==1 else f"({w})^{k}"
        reps[typ].append((name,c,rk))
        mass+=F(1,c)
        print("omitted:",name," order:",o//gcd(o,k)," centralizer:",c,
              " cycles:",typ," residual:",target-mass,flush=True)
        assert mass<=target
        if mass==target:
            return

def words(p,w,left,cap):
    if left==0:
        examine(p,w,cap)
    else:
        for s,q in alphabet.items():
            if mass==target:
                return
            if not w or w[-1]!=s.swapcase():
                words(p[q],w+s,left-1,cap)

for length in range(1,10):
    words(I,"",length,30)
    if mass==target:
        break
if mass!=target:
    rng=random.Random(417)
    for _ in range(60000):
        w="".join(rng.choices(list(alphabet),k=30))
        p=I
        for s in w:
            p=p[alphabet[s]]
        examine(p,w,80)
        if mass==target:
            break
print("total certified mass, unaccounted:",mass,target-mass,flush=True)
```
