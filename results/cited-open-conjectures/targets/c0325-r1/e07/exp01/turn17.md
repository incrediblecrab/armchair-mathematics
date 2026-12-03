```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd,lcm
import base64,zlib,time
import numpy as np
from scipy.optimize import linprog

blob="""c-obkTaqLp2u1&A6)wT|WB(g#Kr;nJE9avlrn`<;1jTE`IBP<w#+#B%$tHLcz46YpYMeE-m=sKo|KQ&-AeN)a3I2_L2e@M}5Qfx37>thtThsu9Q34B(pf`!Bg;%Xaz+hC0t6HXj5p#e+1SVCJnkg{W1CWh#5V1D_B(iCdz=qSpudxto7Z65vumrm(wg_A^D3TF{ffH=>Ied^S4jN$f3mB1VX#<@tG`s5{#;8pFuH{k0b(rSx^N>s`#)n4{R@Sq?z;FWX7qB{$n+BqSV;~N!6Rb<Z#bS7jby38Hz93UfxFz0%ix?q5rYJ#3_yj?21H(zteE}hf#U8+I>XTw=65JGNG4Mg=APm$Oqk--KLi_^UrtTZJAUi?axU|*u%7pl_G86n!8L8;LfIliDr@mB1fQR%fQy<gQD-+_!5=!t=LIKVgtH<LCzZW{5@YyV38^^Uwu=duqf^h?L8=`&TQ<2)<26hS;`YL_|cg0E#u7kMHqheo72eE;jL0vI@Rn%i-tU7h7LosZ(f>gw`pca6=kwSeYh-Feh+C8I@?qGaZt=tNYO`Vq>J}T2&GXrs{V#%VB9>KLg>Y&oiHjq}mHYr#&9fd=TqNUto6b;}o^`dy3S~=HKvH9r$)>8<RfT#fTvmGSpIT&XHSkogFIk+~`38G&_%jGPt&Y_V5ujoAdMDPNzTOcMJ7<U$&=Ei2PvHq+ZcJ`=CY$b~bKyBz7X^^iE8VU=cRyr6JQ3#+lPKt$b5~knCsoCHUe)!$i<CW7V>^Nzn-H+EsDLbNMnjjuPpH%VrY3x7??I~*#RDiM|MJXbVW(pT$sAtsqOs=+1HDCw%L8tzv)t8m^FB@*G!#mW)2gcRh;J{#<MrZq;!JmN1fJOR5EPdR1+Fv$K)}jus|HS&fc9#^k?yNjJBWt*=d+nBh#o?JSOml$W(=&2>Req1pgjHqN*O*D`DF_{}D_k>&VJZa<LfPJxgHX0-<v7FW*<fMBGd!{};XNC3$34pSt{jB2Jt<cc4|`*_9~G8+V|E|~UiZdTdEFZ)Wi`(yWi`)7Wi8J~Wi8K}a;W=#AWl`FX3E&78TB1n+k3XH)nLAzYxxSd%3%B^M6#kKqSg#!4_UNCg3Ade6RPEc^-s>~Q5<0{iXCq3+V$g>eFBDdPKQKATNUjy9npT7@11r>$8Em%S&lA6uD4*98rNI2Y`=pPW8<0a0Z(>~Hy^UVPSK9aEU+`gQ8n6wtQzg68^dmv+<QkSae_MA+X>yfm8{Tv-24tpYxO_EWf}z-D&YKnow-CjJ)2<FAa*uQXOqTt$Agd&3z!U(Wwbo=G5I6B9nF|3gE!M;{V<6dygH!;ChH~~?94@c-7jOGigdcfA8<Is_6)ZsVIDDgeqp3V^@g=)>|+W?v6E#qW?aC+c7GM_)x(0R!j0!Gkx`h{t4%5oIG$nq5yr*x#0hvLW73J<4~Lj7mSb+Bd(0YaKf+&Po^-M@X3t{o{$ti8t}%P2titvTw<cj0a<W<OWm&)~qS#=FV#0J`?{GXTyN~c=8cy&Y#zh&DAz($gudkn~$>Ke6T%QWNGmJ|T^f8QX7uW{9)`WU~DBo(LDZ7vGy(U^17iI7`0{&5xz@6!@nk?{-nh5$wO=4rO&R;c|F!tIXHCdG1M;J}gy(CK%_mT+sT$1!Wy1$e}gWVY(-dL>&8QN})x@};OEH~al?SQhUI?lAQ{dLn>+!+_y?tKTEu4sF&^hH*Q;CZI+!iR9HwzT*oi1`9gSs4U-mr6MM@d$wXuV0bOQ_Dnj^!cV>hsEMD{U-v*F6d@5eW7w)Y@iH{4@%cZvKMruseiMvz)8U5lDqEaWI>lMbdEl{JDhfS=&q*ss=L8Lx467IWbthYnMA?LFOQ_@<#4pCk+s}G?yT^p7glTt#X+87#kvW2|58eNCJtxMlB~Iv8@w5iBdqy^v$AqQ-{9@e{Sk(|8h?Z#@1!4L$b04-hH@P+xYB?7fmmU~?a#<S2Su`@87oiDogKQ{i}RwZyiN!E2Sr?tVE"""
records=zlib.decompress(base64.b85decode(blob)).decode().splitlines()
assert len(records)==219

@lru_cache(None)
def gap(K,x,y):
    return tuple(int(i<x)-int(i<y) for i in range(K-1))
@lru_cache(None)
def prod(a,b):
    return tuple(a[i]*b[j]+(a[j]*b[i] if j!=i else 0)
                 for i in range(len(a)) for j in range(i,len(a)))
@lru_cache(None)
def det(K,A,B,C):
    x,y=A;u,v=B;r,s=C
    return tuple(a-b for a,b in zip(prod(gap(K,x,r),gap(K,v,s)),prod(gap(K,y,s),gap(K,u,r))))
def norm(r):
    g=gcd(*r)
    if not g:return ()
    g*=1 if next(x for x in r if x)>0 else -1
    return tuple(x//g for x in r)
def uncertain(v):
    return not any(v) or min(v)<0<max(v)
def sg(a):return (a>0)-(a<0)
def opts(K,M,A,B):
    x,y=A;u,v=B
    if y==v:return {K+1:()} # horizontal
    if x==u:return {K+2:()} # vertical
    out={}
    for d in M:
        if d in (x,y,u,v):continue
        r=det(K,A,B,(d,d))
        if uncertain(r):out[d]=(norm(r),) if any(r) else ()
    z=tuple(h-j for h,j in zip(gap(K,x,u),gap(K,y,v)))
    if uncertain(z):out[K]=tuple(norm(prod(z,gap(K,k+1,k))) for k in range(K-1) if any(z))
    return out

# Signs at a vertex A using directions (d-x,d-y), (1,1),
# (1,0), (0,1). Cyclic determinants from all three vertices must
# agree, even when the sign test with unspecified gaps is inconclusive.
def predict(K,A,B,C,i,j):
    x,y=A
    def vec(w):
        return ((w-x,w-y) if w<K else ((1,1),(1,0),(0,1))[w-K])
    a,b=vec(i);c,d=vec(j)
    # Evaluating the direction determinant on equally spaced ranks is
    # exact for its sign: for two finite marks it is (j-i)*(y-x);
    # for any infinite mark it is a single signed difference or constant.
    z=sg(a*d-b*c)
    def lam(U,r,s):
        return sg(U[0]-x)*sg(r) if r else sg(U[1]-y)*sg(s)
    return z*lam(B,a,b)*lam(C,c,d)

stats=Counter()
@lru_cache(maxsize=24000)
def cert(rows):
    if not rows:return False
    G=np.array(sorted(rows),dtype=np.int64).T
    z=linprog(np.zeros(G.shape[1]),A_ub=np.vstack((-G,-G.sum(axis=0))),
              b_ub=[0]*len(G)+[-1],bounds=(None,None),method='highs')
    if not z.success:return False
    for lim in (50,1000,100000,10000000):
        rats=[Fraction(float(x)).limit_denominator(lim) for x in z.x]
        den=lcm(*(q.denominator for q in rats));v=[int(q*den) for q in rats]
        y=[sum(int(c)*u for c,u in zip(col,v)) for col in G]
        if min(y)>=0 and max(y)>0:
            stats['verified separators']+=1
            return True
    return False

def process(record):
    K,mb,wt,*vs=map(int,record.split())
    M=tuple(w for w in range(K) if mb>>w&1)
    B=[divmod(h,K) for h in vs]
    edges=list(combinations(range(10),2));ix={e:i for i,e in enumerate(edges)}
    O=[opts(K,M,B[i],B[j]) for i,j in edges]
    assert all(O)
    D=[set(q) for q in O]
    def rows(D):return frozenset(r for q,d in zip(O,D) if len(d)==1 for r in q[next(iter(d))])
    if cert(rows(D)):return 'forced pair equations'
    tables=[]
    for i,j,k in combinations(range(10),3):
        a,b,c=ix[i,j],ix[j,k],ix[i,k]
        r=det(K,B[j],B[k],B[i])
        signs=({-1,0,1} if min(r)<0<max(r) else {sg(next((x for x in r if x),0))})
        ts=[]
        for u,v,w in product(D[a],D[b],D[c]):
            s=predict(K,B[i],B[j],B[k],u,w)
            if s in signs and s==predict(K,B[j],B[k],B[i],v,u)==predict(K,B[k],B[i],B[j],w,v):
                ts.append((u,v,w))
        if not ts:return 'one triangle'
        tables.append(((a,b,c),ts))
    def propagate(D):
        while True:
            changed=False
            for es,table in tables:
                good=[t for t in table if all(v in D[e] for e,v in zip(es,t))]
                if not good:return False
                for e,vv in zip(es,zip(*good)):
                    h=set(vv)
                    if h!=D[e]:D[e]=h;changed=True
            if not set(M)<=set.union(*D):return False
            if not changed:return True
    if not propagate(D):return 'triangle propagation / unsafety'
    if cert(rows(D)):return 'propagated pair equations'
    def visit(D):
        if not propagate(D) or cert(rows(D)):return False
        j=min((i for i in range(len(D)) if len(D[i])>1),key=lambda i:len(D[i]),default=None)
        if j is None:return True
        for w in sorted(D[j]):
            T=D[:];T[j]={w}
            if visit(T):return True
        return False
    return 'unresolved relaxation' if visit(D) else 'exhaustive owner branches'

t0=time.monotonic();pending=[];out=Counter();weighted=Counter()
for i,r in enumerate(records):
    if time.monotonic()-t0>255:
        pending+=records[i:];break
    reason=process(r);out[reason]+=1;weighted[reason]+=int(r.split()[2])
    if reason=='unresolved relaxation':pending.append(r)
print("8,10 six red on p-line, exterior reds collinear with p:",dict(out),
      "layout-orbit weighted",dict(weighted),dict(stats),"pending",len(pending))
if pending:print("pending records",pending)
```
