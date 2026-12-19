```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd,isqrt
from tempfile import TemporaryDirectory
from pathlib import Path
import base64,zlib,subprocess

# Audit which residual patterns genuinely pass *every* four-subset test.
# A missing witness is not counted as an exclusion. Retain the residual masks
# compactly so that a later exact rank-one test can target just their pairs.
b4='c-jTQ0k)zb006*;h=7DbNJM04N@iAkD!1-`vYi1L1TY6V0;m852804y0$zby03pFvfkp$p1A7bX0UR9YdT<`VFoH3FZ~@C5JR?Xi@Op#qFM}w<G-EvDbymwvs!W^A*v$9YG-vaYJz^G9mfkSO5D|z=NEl=l6bi})svT?$JbLKQ@G`@DgwF)y3#JeJd~-x|%yP<e<8tToValf^f22IE`TL6sh6qK3BPP&BBEChHLTZon0l5zO5p@BbCp69|+|cre?g_<D!DJy#p=@E=!urC8BCeR!m<qg6m^Zi<SRHWV@UF$S!>5491&2GnM!dZ6bH#sOLM7pv)P_h)bW4mUwkK{NZ6JOk{Y-|1Op!cRS}MvKs*bd2sp;t6(!)U83+-llP4xMt@mDfka#KoIx=@B#PKoh76OQSQnKRoD%w5<pvN5ttV%Imjt!(+X;dWz&%@8*sZI&;u9IuaDv|OIJ>bO30GxGMvPYdrJ{4Z5?TS;HJx$=)%_<9%W!(6xbdj1JD2yKN9!c4->!bcHS*#xOCayLnPlkP5$4|$5ROR|5-ah2iU*34VGY}=@sN$IO{Pjy~Z_%;6B^sBZ{eTce!Y5y_y&$yR4t)}~${<pVj|47z->~XdJ=Z;_3{#-Zo*YqC}2|dF'
bd='c-lRZ4^R|U9LK+JcR5#uTv6acPxla%L=lJ6F)e!sq!fs!GH8-<rv1@UDH|+B?(s*Z$bq!U(2`R##~HMSGQ~f5nv6|oIhy>@neO~EsHkWoa_D(%Z||}<v%7D9`+eWf_xIkqwHBYIwH(p9ANyDN_Gm>8ZGu<xz2q+PdE34BK6>Q#HXm>L`@wd{w&RZGrhTil-sPPK*3Lb->fYI8ldt;N!>#`P{$&SG-#vGHjnCU#*}bJU<LD1%UPtSKM~ye0oT;0A@nq_GZT{*EzjnJ`KKfu{cf*B0#&s|H(30BIQZ1r)(V3p!OJP>Ev)O%k#WYVu(XMu>;`h=GQ|koW?{Z8SJnL5J?%MfA!{mL*c+q4%=FfWVZj*ntmRWn>bhl^9_S*WEH+;8to<H(eQDc~<&2Zew?s}(jX@)l7YWJ=+b;XW{Pi|#TF~L@lRcP$0S(_KV@WRAslC{!Xm_}Ut4jv5myjt*qU~V1v%1qN~&kJ*EVhIim!tjFnw0cnjTQQMz%s$yP20N}qnD2$M@~|NtxAWun8*a{95WT0Prv~%9x$ZUpMD%9wieztH+aBYb)TJf#Z!4X;w_G`$u)GpTyj`0>Q?EVDj48fj&0Bdmhftwp5MynpYQn$2cuM-_aR^vP&EdKzIA!~aFDs{;2htrWva<O3(HoQDEO^{JIv<mlCgvPyPh@$*<V~HC<i0yGH?DITEaxvuZsWXdqjCh6m^eH~o)bgcWPG)C`sJGM`j<IHjF4P@xX7^gHqyn<M&x>P(GX6D&8iphb@HCVhP><B1hk)UZF$Cg;_`zVW<~I*IQLmC!N{aB_RX?rcpWrV6_K+0sIVVEmRdgb!k-mNm16HZ^u&$6X-JZkMSVueb?Lm<DN^aTxZd!|7oWl?{boA!W8=tp6)B<5s45PXM^RGv)0@+}fvN#fhSsr)D}-eV9^m7hV=rA*C_2{>nf0?mx*{SUXPcK$g2EUmJ7X24)g(Ln788M?DkTJ<KMU_8-j$I~2HWz(Y)d2}6XN<@es?(7y0|{DNR<e)pbP}XpcW!v?im7?=;?f0P6KBiDoLuQB4!Xq##h3=)(QbhR&o;z+0>r&%bW;1Z@1Vol>Y_;glM1-&V`FIgbKQO5O`Qn1`NT=qd=uF6)KGf_Qt3{C}4<03e*uqQJ#~2jpIHHiZcP8O<-mPO8!#x!+OLq7k80mg&RdttP@Bm;-LUiCMTQM^FL5XMVT2D<KrZ5;vB4^Ok|Le&Q&uN!fVtRDe@JZV3hR-rNu@JmBaNpL0fDDPYhKpN48#xx9~T{Gg659cftg?AaQdWpfX;8jfdeP2#l8~KU5-3QlJ;rY6D*cE@mYGmX6~h$OI~aU-Ua&57-5Q5KhrY=zroWg;@hS7XpdPAaRaSR=F}z;cxLUfNqdvhNpuk)Y&?OtIYgjdL~X4K?6Se#`7^Spbk`^6Ls^z8Hqsys&~iR5+JF%Le#NOhXTsmR~Y5SoPm-+$52E6SID4&BuLWbBrsJ;aGQhBg~8r}ez7#zy{<3^Qlk8+RaNj|qxxZl2yAp<GZ4#}1Jh;BHt5@A<G6nTPe_`i'
unpack=lambda b:zlib.decompress(base64.b85decode(b))
r=unpack(b4); bb=unpack(bd)
cuts={tuple(d*x for x in z) for n in range(0,len(r),3) for z in [r[n:n+3]] for d in range(1,56//z[-1]+1)}
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
sh=defaultdict(list); model={}
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i);d=sp(gcd(a,b));uv=(a//d**2,b//d**2)
    sh[uv].append((i,j,k,d));model[i,j,k]=uv
keys=sorted(sh)
done={g for g in range(len(keys)) if bb[g>>3]>>(g&7)&1}
assert len(cuts)==419 and len(done)==3301
cpp=r'''
#include<cstdio>
#include<cstdint>
using M=uint64_t;
M ban[57][57][57],mask=1;int cls[57][57][57],sel[13],st[11600],tick;
void dfs(int d,M cand){
 int need=13-d,cnt=__builtin_popcountll(cand);
 while(cnt>=need){
  M b=cand&-cand;int n=__builtin_ctzll(b);cand^=b;--cnt;sel[d]=n;
  if(need==1){
   ++tick;bool repeat=false;
   for(int a=0;a<10&&!repeat;a++)for(int i=a+1;i<11&&!repeat;i++)
    for(int j=i+1;j<12&&!repeat;j++)for(int k=j+1;k<13;k++){
     int h=sel[a],g=cls[sel[i]-h][sel[j]-h][sel[k]-h];
     if(g&&st[g]==tick){repeat=true;break;}st[g]=tick;
    }
   if(!repeat)printf("%llu\n",(unsigned long long)(mask|b));continue;
  }
  M c=cand;
  for(int j=1;j<d&&c;j++)for(int i=0;i<j;i++)c&=~ban[sel[i]][sel[j]][n];
  if(__builtin_popcountll(c)>=need-1){mask^=b;dfs(d+1,c);mask^=b;}
 }
}
int main(){
 int nc,nr;if(scanf("%d%d",&nc,&nr)!=2)return 1;
 for(int i,j,k;nc--;){if(scanf("%d%d%d",&i,&j,&k)!=3)return 1;
  for(int a=0;a+k<57;a++)ban[a][a+i][a+j]|=M(1)<<(a+k);}
 for(int i,j,k,g;nr--;){if(scanf("%d%d%d%d",&i,&j,&k,&g)!=4)return 1;cls[i][j][k]=g;}
 dfs(1,(M(1)<<57)-2);
}
'''
rows=[(i,j,k,g+1) for g in done for i,j,k,d in sh[keys[g]]]
inp=f"{len(cuts)} {len(rows)}\n"+"".join("%d %d %d\n"%c for c in cuts)+"".join("%d %d %d %d\n"%v for v in rows)
with TemporaryDirectory() as tmp:
    path=Path(tmp);(path/'m.cpp').write_text(cpp)
    subprocess.run(['g++','-O3','-mpopcnt',str(path/'m.cpp'),'-o',str(path/'m')],check=True)
    masks=sorted(map(int,subprocess.run([str(path/'m')],input=inp,text=True,capture_output=True,check=True).stdout.split()))
assert len(masks)==417
sets=[tuple(i for i in range(57) if m>>i&1) for m in masks]
def sq(n):return n>=0 and isqrt(n)**2==n
def add(P,Q,u,v):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else:m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y
@lru_cache(None)
def extra(u,v):
    pts=[]
    for b in (1,2,3):
        for a in range(min(v*b*b+1000,12000)+1):
            if gcd(a,b)!=1:continue
            n=a*(a-u*b*b)*(a-v*b*b)
            if n>0 and sq(n):
                pts.append((F(a,b*b),F(isqrt(n),b**3)))
                if len(pts)==16:return pts
    return pts
@lru_cache(None)
def witness(i,j,k):
    u,v=model[i,j,k];d=sp(gcd(k*(j-i),j*(k-i)));ds=d*d
    P=(F(j*k,ds),F(-i*j*k,d**3))
    def test(Q):
        if Q is None:t=F(0)
        elif Q[0]==P[0]:return
        else:t=F(i*j*k,j*k-ds*Q[0])
        if t>0:return
        z=[h*t.denominator-t.numerator for h in (0,i,j,k)]
        if all(sq(z[-1]*w) for w in z):return t
    U=add(P,P,u,v);R=P
    for _ in range(12):
        R=add(R,U,u,v);t=test(R)
        if t is not None:return t
        if R==P:break
    for V in extra(u,v):
        D=add(V,V,u,v);R=S=P
        for _ in range(4):
            R=add(R,D,u,v);S=add(S,(D[0],-D[1]) if D else None,u,v)
            for Q in (R,S):
                t=test(Q)
                if t is not None:return t
    return None

four_ok=[]; missing=Counter();reps=[];examples={}
for I in sets:
    U=set();bkt=defaultdict(list)
    for A in combinations(I,4):
        h=A[0];z=tuple(i-h for i in A[1:]);d=gcd(*z)
        key=tuple(i//d for i in z)
        if witness(*key) is None:U.add(key)
        bkt[model[z]].append(A)
    four_ok.append(not U);missing.update(U)
    rep={uv for uv,L in bkt.items() if len(L)>1}
    reps.append(rep)
    if not U:examples[I]={uv:bkt[uv] for uv in rep}

prid={-1:0}
@lru_cache(None)
def bits(n):
    v=0
    if n<0:v=1;n=-n
    p=2
    while p*p<=n:
        if n%p==0:
            odd=0
            while n%p==0:n//=p;odd^=1
            if odd:v|=1<<prid.setdefault(p,len(prid))
        p+=1
    if n>1:v|=1<<prid.setdefault(n,len(prid))
    return v
@lru_cache(None)
def high(uv):
    u,v=uv;es=(0,u,v);basis={};gens=[]
    def include(a,b):
        key=0
        for j,e in enumerate(es[:2]):
            t=a-e*b*b
            if not t:
                z=[e-h for h in es if h!=e];t=z[0]*z[1]
            k=bits(t)
            while k:
                z=k&-k;k-=z;key|=1<<(2*(z.bit_length()-1)+j)
        while key:
            j=key.bit_length()-1
            if j not in basis:basis[j]=key;gens.append((a,b));break
            key^=basis[j]
    for e in es:include(e,1)
    for i,j,k,d in sh[uv]:include(j*k,d)
    if len(gens)<4:
        for b in (1,2,3,4):
            for a in range(min(v*b*b+1000,25000)+1):
                if gcd(a,b)!=1:continue
                n=a*(a-u*b*b)*(a-v*b*b)
                if n>0 and sq(n):
                    include(a,b)
                    if len(gens)>=4:return tuple(gens)
    return tuple(gens)
norum=[all(len(high(uv))>=4 for uv in rs) for rs in reps]
print("All-four-witnessed?, all repeated ranks >=2?: (anchored,placed)")
for a in (True,False):
    for b in (True,False):
        z=[I for I,u,v in zip(sets,four_ok,norum) if u==a and v==b]
        print(a,b,len(z),sum(57-I[-1] for I in z))
print("Unwitnessed primitive four-shapes and their residual supports:",missing.most_common())
blind=[I for I,a,b in zip(sets,four_ok,norum) if a and b]
if blind:
    I=min(blind,key=lambda I:(len(examples[I]),I))
    print("Explicit all-four-witnessed pattern provably inaccessible to a rank-one pair:",I)
    print("Its repeated models, four-sets, and four independent Kummer witnesses (a,b) for x=a/b²:",
          [(uv,ls,high(uv)[:4]) for uv,ls in examples[I].items()])
openrep=Counter(uv for rs,ok in zip(reps,four_ok) if ok for uv in rs if len(high(uv))<4)
print("Top unclassified repeats *among all-four-witnessed*:",openrep.most_common(24))
# Use reflection only if the reflected mask is in the residual set, and
# record its orientation separately; do not assume orientation invariance.
def flip(m):return int(bin(m)[2:][::-1],2)
canon=sorted({min(m,flip(m)) for m in masks})
ms=set(masks);vals=[];last=0
for m in canon:
    flag=(m in ms)+2*(flip(m) in ms)
    vals.append(4*(m-last)+flag);last=m
buf=bytearray()
for n in vals:
    while n>=128:buf.append((n&127)|128);n>>=7
    buf.append(n)
print("417 residual masks, delta and orientation varints:",base64.b85encode(zlib.compress(buf,9)).decode())
```
