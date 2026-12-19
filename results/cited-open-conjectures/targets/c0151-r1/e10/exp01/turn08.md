```python
import base64, zlib, json, hashlib, itertools as it, math
from fractions import Fraction as F
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp

encoded = """c-mc7Npd7H2>i>ORncM<yv5P~|HdSswjI9M)m384Oh8}4i?)UxUteE)ZTx+XM`o^vW$%pl`g&Lwoq8ZV;6LyBiU%T7QC|<7uq)RYS+e^qJmWtiJna2~!&PGuCyCT61bn~CUk7$dI=QIA?+QnINyS%MYUOHab~?7SToVF!TA_$>gFh2%BTT=zZv?)mzu44r_ENe>xf3>mm*_asaSZ;s6Jc52ndHi`f!pXvde$SSi!rSifb#M3tou_r7eez9nbP2cj5<Rkf-LLFm+?gzhd$YBQ$R>=vZC_V2T5pU0fQ8#6wb0NQ`UJ$m1uv%p^!<d6Nt+ps<b8*zuSviC+0i^4lWZ9DOV1Z^Z%*3+J>2(s}c{|JL)vdx|%o_2GBTlmL!JBhGY9jTB94#JJ`ApclbT>Qy4ajPNR$m5};_Q(CVlqsR{ugI+n_41UL-c0dGZxUYUCFSC$#eWD*!bK)}{X!k5b+(o7=<`0x*^bY)Z`9DULy2(FMZ)k&ygh&&@qI=sxfxNZgFOUHBgmK#9Zz7<s&uJ+(y&blPKHJ}5>DKOMef{i%=piT-$x=MF7DnNJGzK!Zv_vErDyT8>E^qXk3zyRlINiS<>=js`rDpR}7B`8wocNbki3_8U})5{qgrL45w@M454?*|3}w^jYzxj>i;5?wd`HC{h7>A=$Y7d&V6hpggT;Xdg;!B-7jFpmgxK!hl}GC3op$L%r}xn%O%cg!F(*eNo3n4oI$?n)z!1h~vFZvT};pGjmlelYqXKLYC<qVU<>u4iW30Ry)ghsh$lhaJAOW74b3o+)LMrRWw)DdG-hk+Z3~L^3C;$@Ka3bDdAU$U`>`LP2^5kFLpC)<^@^^ug`)4A?U!8Wo?WW2%)=-jg}yyDg@Bfvk<-N<Vx@0glH7^G;|C+o|Rh-rZ(aqf}@1my)`>FsEA5w9g&bT0^p(fldsU5l2%-HRk262=luMFb$?{h9TrS)bl-~#psORSUfARTK={<vWjL)dMzFsO+jIPxO&7r{q(DhBegWt!o1l!XZZl>qYFqzhVwPUMLsd*s^h8RZ#VbwphFQmFxup>-Lb-V)1*Q(7zGS6&Yeqk)4jFCo#SZSMk~a)+K7#L&uV4$T`duMtQ)U)OdUS8;djqm?X!JpC@;F2QsgpM0>1kUt7b+jRUuuH*P<T9;%3kza&86h?+eLY<=WldbN#*kQ2<fK{Y2E{MRj8_-^nLEIsT2CALGio%mj*NiI8oA7I_JY!U&b22@+WCAJYjKi+_bRhCS{&knj<C0Va);Y=*mw*>CF`_}iR2YjbDD;B^(>^uq6>F6X!z9#FyG@E=RYxK2gdakkQnLo)@mC#6YFV7`HUZYsU9<P+Ih)1Z~@c3znDe2yN-6e96!UBecuz1NklX|0dFiV%PjXUw^mis^Q*HIbaZ?XO|jAA3^Gh+->17j}?XZ5ON~;a}D=*7C=iaX|&yCxHRWiyf0n5;qP@19*u4e*XtvJ8&%"""
payload = zlib.decompress(base64.b85decode(encoded))
assert hashlib.sha256(payload).hexdigest() == "e40a692cdf8b80eea6beb5bc60078873b5ff2e9a550b787d617be3d3ea2c5028"
small, fine, factors, anchors = json.loads(payload)
print("decoded rational matrix data:",payload.decode(),flush=True)

def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]
def edge(i,j):
    a,b=min(i,j),max(i,j)
    return 1 << (b*(b-1)//2+a)
def mask(H):
    return sum(edge(i,j) for i,j in H.edges())
def color_mask(q):
    return sum(edge(i,j) for i,j in pairs(len(q)) if q[i]!=q[j])
def is_k4_free(m,n):
    return not any(all(m&edge(i,j) for i,j in it.combinations(t,2)) for t in it.combinations(range(n),4))

# Rebuild the bases by scalar permutations, and decode the factors as Fractions.
blocks=[]
for r,ty,data in factors:
    k=(8+r)//2
    table={}
    for m in range(1<<math.comb(k,2)):
        if (r==2 and (m&1)!=ty) or not is_k4_free(m,k):
            continue
        def relabel(p):
            return sum(edge(i,j) for i,j in pairs(k) if m&edge(p[i],p[j]))
        table[m]=min(relabel(tuple(range(r))+q) for q in it.permutations(range(r,k)))
    basis=sorted(set(table.values()))
    pos={v:i for i,v in enumerate(basis)}
    lut=np.full(1<<math.comb(k,2),-1,dtype=int)
    for m,b in table.items(): lut[m]=pos[b]
    assert len(data)==len(basis)
    root=() if not r else (0,ty)
    v=Counter(int(lut[color_mask(root+q)]) for q in it.product(range(3),repeat=k-r))
    pivot=max(range(len(basis)),key=lambda i:v[i])
    Y=[[F(a,fine if v[i] else small) for a in row] for i,row in enumerate(data)]
    for j in range(2):
        Y[pivot][j]=-sum(v[i]*Y[i][j] for i in v if i!=pivot)/v[pivot]
        assert sum(v[i]*Y[i][j] for i in v)==0
    terms=[(F(1),[y[j] for y in Y]) for j in range(2)]
    for r1,t1,zz,cc in anchors:
        if (r1,t1)!=(r,ty): continue
        z=[0]*len(basis)
        for i,a in zz: z[i]=a
        assert F(cc)>0 and sum(v[i]*z[i] for i in v)==0
        terms.append((F(cc),z))
    Q=np.array([[sum(c*z[i]*z[j] for c,z in terms) for j in range(len(basis))]
                for i in range(len(basis))],dtype=object)
    rank=sp.Matrix([z for c,z in terms]).rank()
    print("basis",r,ty,basis,"balanced counts",sorted(v.items()),"pivot",pivot,"PSD rank",rank,flush=True)
    blocks.append((r,ty,lut,Q))

# Independent exhaustive cover: take *every* valid extension of every K4-free
# seven-vertex atlas graph. No eight-vertex isomorphism test or degree pruning
# is needed. Each eight-vertex isomorphism class occurs at least once.
cover=[]
for H in nx.graph_atlas_g():
    if len(H)!=7: continue
    m=mask(H)
    if not is_k4_free(m,7): continue
    tri=[sum(1<<i for i in t) for t in it.combinations(range(7),3)
         if all(m&edge(i,j) for i,j in it.combinations(t,2))]
    for a in range(128):
        if not any((a&t)==t for t in tri): cover.append(m|(a<<21))
print("atlas extension cover:",len(cover),flush=True)

# Coefficient of each cycle via self-avoiding-path DP, closing at the least
# vertex. Multiplying by k allows any of its k slots to be the least one.
y=sp.Symbol("y")
g=45-40*y+4*y**2+7*y**3-2*y**4
f=sp.Poly(y**2*(1+y)**2*g/45,y)
alpha=[F(f.nth(k))*3**k for k in range(2,9)]
assert sp.expand(45*(f.as_expr()-y**2)-y**3*(2-y)*(
       (y-sp.Rational(7,4))**2*(2*y**2+8*y+sp.Rational(63,8))+y/16+sp.Rational(113,128)))==0
cycle_scale=math.lcm(*[(a/math.perm(8,k)).denominator for k,a in enumerate(alpha,2)])
def raw_slack(A):
    cnt=[0]*9
    for start in range(7):
        rem=range(start+1,8)
        dp={}
        for k in range(1,8-start):
            for T in it.combinations(rem,k):
                for v in T:
                    prev=tuple(j for j in T if j!=v)
                    path=A[start,v] if not prev else sum(dp[prev,w]*A[w,v] for w in prev)
                    dp[T,v]=path
                    cnt[k+1]=cnt[k+1]+path*A[v,start]*(k+1)
    return 4*cycle_scale-sum(int(a*cycle_scale/math.perm(8,k))*cnt[k] for k,a in enumerate(alpha,2))

Qscale=math.lcm(*(x.denominator for _,_,_,Q in blocks for x in Q.flat))
grams=[np.array([[int(Qscale*x) for x in row] for row in Q],dtype=object) for _,_,_,Q in blocks]
tot_scale=math.lcm(cycle_scale,1120*Qscale)
def residual(gs):
    A={(i,j):((gs&edge(i,j))!=0).astype(np.int64)
       for i in range(8) for j in range(8) if i!=j}
    def raw(q):
        return sum(A[q[i],q[j]]*edge(i,j) for i,j in pairs(len(q)))
    R=raw_slack(A).astype(object)*(tot_scale//cycle_scale)
    for b,(r,ty,lut,_) in enumerate(blocks):
        acc=np.zeros(len(gs),dtype=object)
        for roots in it.permutations(range(8),r):
            good=np.arange(len(gs)) if r==0 else np.flatnonzero(A[roots]==ty)
            free=tuple(i for i in range(8) if i not in roots)
            subs=list(it.combinations(free,len(free)//2))
            flags={u:lut[raw(roots+u)[good]] for u in subs}
            assert all((idx>=0).all() for idx in flags.values())
            # Treat the private halves as unordered; Q is symmetric.
            for u in subs:
                if free[0] not in u: continue
                other=tuple(i for i in free if i not in u)
                acc[good]+=2*grams[b][flags[u],flags[other]]
        denom=(70 if r==0 else 1120)*Qscale
        R-=acc*(tot_scale//denom)
    pi1=sum((sum(A[i,j] for i,j in it.combinations(t,2))==1).astype(int)
            for t in it.combinations(range(8),3))
    assert np.array_equal(R==0,pi1==0) and all(a>=0 for a in R)
    return R
minimum=None
witness=None
zero=0
for batch in np.array_split(np.array(cover,dtype=np.int64),max(1,len(cover)//1600)):
    R=residual(batch)
    zero+=np.count_nonzero(R==0)
    ix=[i for i,a in enumerate(R) if a>0]
    if ix:
        i=min(ix,key=lambda i:R[i])
        if minimum is None or R[i]<minimum:
            minimum=int(R[i]); witness=int(batch[i])
value=F(minimum,tot_scale)
assert value==F(3703103893,281857228800)
print("independent exhaustive rational verification: zero rows in redundant cover",zero,
      "strictly positive rows",len(cover)-zero,"minimum positive",value,
      "attaining mask",witness,"edges",[p for p in pairs(8) if witness&edge(*p)],
      "common Gram denominator",Qscale,"common residual denominator",tot_scale)
```
