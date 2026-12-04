```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd,isqrt
import base64,zlib,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

cuts85='c-jTQ0k)zb006*;h=7DbNJM04N@iAkD!1-`vYi1L1TY6V0;m852804y0$zby03pFvfkp$p1A7bX0UR9YdT<`VFoH3FZ~@C5JR?Xi@Op#qFM}w<G-EvDbymwvs!W^A*v$9YG-vaYJz^G9mfkSO5D|z=NEl=l6bi})svT?$JbLKQ@G`@DgwF)y3#JeJd~-x|%yP<e<8tToValf^f22IE`TL6sh6qK3BPP&BBEChHLTZon0l5zO5p@BbCp69|+|cre?g_<D!DJy#p=@E=!urC8BCeR!m<qg6m^Zi<SRHWV@UF$S!>5491&2GnM!dZ6bH#sOLM7pv)P_h)bW4mUwkK{NZ6JOk{Y-|1Op!cRS}MvKs*bd2sp;t6(!)U83+-llP4xMt@mDfka#KoIx=@B#PKoh76OQSQnKRoD%w5<pvN5ttV%Imjt!(+X;dWz&%@8*sZI&;u9IuaDv|OIJ>bO30GxGMvPYdrJ{4Z5?TS;HJx$=)%_<9%W!(6xbdj1JD2yKN9!c4->!bcHS*#xOCayLnPlkP5$4|$5ROR|5-ah2iU*34VGY}=@sN$IO{Pjy~Z_%;6B^sBZ{eTce!Y5y_y&$yR4t)}~${<pVj|47z->~XdJ=Z;_3{#-Zo*YqC}2|dF'
done85='c-lRZ4^R|U9LK+JcR5#uTv6acPxla%L=lJ6F)e!sq!fs!GH8-<rv1@UDH|+B?(s*Z$bq!U(2`R##~HMSGQ~f5nv6|oIhy>@neO~EsHkWoa_D(%Z||}<v%7D9`+eWf_xIkqwHBYIwH(p9ANyDN_Gm>8ZGu<xz2q+PdE34BK6>Q#HXm>L`@wd{w&RZGrhTil-sPPK*3Lb->fYI8ldt;N!>#`P{$&SG-#vGHjnCU#*}bJU<LD1%UPtSKM~ye0oT;0A@nq_GZT{*EzjnJ`KKfu{cf*B0#&s|H(30BIQZ1r)(V3p!OJP>Ev)O%k#WYVu(XMu>;`h=GQ|koW?{Z8SJnL5J?%MfA!{mL*c+q4%=FfWVZj*ntmRWn>bhl^9_S*WEH+;8to<H(eQDc~<&2Zew?s}(jX@)l7YWJ=+b;XW{Pi|#TF~L@lRcP$0S(_KV@WRAslC{!Xm_}Ut4jv5myjt*qU~V1v%1qN~&kJ*EVhIim!tjFnw0cnjTQQMz%s$yP20N}qnD2$M@~|NtxAWun8*a{95WT0Prv~%9x$ZUpMD%9wieztH+aBYb)TJf#Z!4X;w_G`$u)GpTyj`0>Q?EVDj48fj&0Bdmhftwp5MynpYQn$2cuM-_aR^vP&EdKzIA!~aFDs{;2htrWva<O3(HoQDEO^{JIv<mlCgvPyPh@$*<V~HC<i0yGH?DITEaxvuZsWXdqjCh6m^eH~o)bgcWPG)C`sJGM`j<IHjF4P@xX7^gHqyn<M&x>P(GX6D&8iphb@HCVhP><B1hk)UZF$Cg;_`zVW<~I*IQLmC!N{aB_RX?rcpWrV6_K+0sIVVEmRdgb!k-mNm16HZ^u&$6X-JZkMSVueb?Lm<DN^aTxZd!|7oWl?{boA!W8=tp6)B<5s45PXM^RGv)0@+}fvN#fhSsr)D}-eV9^m7hV=rA*C_2{>nf0?mx*{SUXPcK$g2EUmJ7X24)g(Ln788M?DkTJ<KMU_8-j$I~2HWz(Y)d2}6XN<@es?(7y0|{DNR<e)pbP}XpcW!v?im7?=;?f0P6KBiDoLuQB4!Xq##h3=)(QbhR&o;z+0>r&%bW;1Z@1Vol>Y_;glM1-&V`FIgbKQO5O`Qn1`NT=qd=uF6)KGf_Qt3{C}4<03e*uqQJ#~2jpIHHiZcP8O<-mPO8!#x!+OLq7k80mg&RdttP@Bm;-LUiCMTQM^FL5XMVT2D<KrZ5;vB4^Ok|Le&Q&uN!fVtRDe@JZV3hR-rNu@JmBaNpL0fDDPYhKpN48#xx9~T{Gg659cftg?AaQdWpfX;8jfdeP2#l8~KU5-3QlJ;rY6D*cE@mYGmX6~h$OI~aU-Ua&57-5Q5KhrY=zroWg;@hS7XpdPAaRaSR=F}z;cxLUfNqdvhNpuk)Y&?OtIYgjdL~X4K?6Se#`7^Spbk`^6Ls^z8Hqsys&~iR5+JF%Le#NOhXTsmR~Y5SoPm-+$52E6SID4&BuLWbBrsJ;aGQhBg~8r}ez7#zy{<3^Qlk8+RaNj|qxxZl2yAp<GZ4#}1Jh;BHt5@A<G6nTPe_`i'
unpack=lambda b:zlib.decompress(base64.b85decode(b))
r=unpack(cuts85)
cuts={tuple(d*x for x in z) for n in range(0,len(r),3) for z in [r[n:n+3]] for d in range(1,56//z[-1]+1)}
bitmap=unpack(done85)
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
sh=defaultdict(list)
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i);d=sp(gcd(a,b))
    sh[a//d**2,b//d**2].append((i,j,k,d))
keys=sorted(sh)
done={g for g in range(len(keys)) if bitmap[g>>3]>>(g&7)&1}
assert len(cuts)==419 and len(keys)==11563 and len(done)==3301
old=[(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
     (0,16,17,18,25,50),(0,18,25,26,27,50),(0,1,11,13,30,45),(0,2,11,15,24,26)]
oldm={sum(1<<(a+d*x) for x in J) for I in old for J in (I,tuple(I[-1]-x for x in I))
      for d in range(1,56//I[-1]+1) for a in range(57-d*I[-1])}
cpp=r'''
#include<cstdio>
#include<cstdint>
#include<vector>
using M=uint64_t;
std::vector<M> old;
M ban[57][57][57],mask=1;int modl[57][57][57],sel[13],tick,mark[11600],done[11600];
long long ct[2][2][2];
void tally(){
 ++tick;int f=0,o=0;
 for(int a=0;a<10&&!f;a++)for(int b=a+1;b<11&&!f;b++)for(int c=b+1;c<12&&!f;c++)
 for(int d=c+1;d<13;d++){
   int h=sel[a],g=modl[sel[b]-h][sel[c]-h][sel[d]-h];
   if(done[g]&&mark[g]==tick){f=1;break;}mark[g]=tick;
 }
 for(M x:old)if((x&mask)==x){o=1;break;}
 ++ct[o][f][0];ct[o][f][1]+=57-sel[12];
 if(!o&&!f)printf("S %llu\n",(unsigned long long)mask);
}
void dfs(int d,M cand){
 int need=13-d,cnt=__builtin_popcountll(cand);
 while(cnt>=need){
  M b=cand&-cand;int n=__builtin_ctzll(b);cand^=b;--cnt;sel[d]=n;
  if(need==1){mask^=b;tally();mask^=b;continue;}
  M c=cand;
  for(int j=1;j<d&&c;j++)for(int i=0;i<j;i++)c&=~ban[sel[i]][sel[j]][n];
  if(__builtin_popcountll(c)>=need-1){mask^=b;dfs(d+1,c);mask^=b;}
 }
}
int main(){
 int nc,nr,no,nd;if(scanf("%d%d%d%d",&nc,&nr,&no,&nd)!=4)return 1;
 for(int i,j,k;nc--;){if(scanf("%d%d%d",&i,&j,&k)!=3)return 1;
 for(int a=0;a+k<57;a++)ban[a][a+i][a+j]|=M(1)<<(a+k);}
 for(int i,j,k,g;nr--;){if(scanf("%d%d%d%d",&i,&j,&k,&g)!=4)return 1;modl[i][j][k]=g;}
 for(unsigned long long x;no--;){if(scanf("%llu",&x)!=1)return 1;old.push_back(x);}
 for(int g;nd--;){if(scanf("%d",&g)!=1)return 1;done[g]=1;}
 dfs(1,(M(1)<<57)-2);
 for(int o=0;o<2;o++)for(int f=0;f<2;f++)printf("T %d %d %lld %lld\n",o,f,ct[o][f][0],ct[o][f][1]);
}
'''
toid={tuple(z[:3]):g for g,uv in enumerate(keys) for z in sh[uv]}
inp=f"{len(cuts)} {len(toid)} {len(oldm)} {len(done)}\n"+"".join("%d %d %d\n"%c for c in cuts)
inp+="".join("%d %d %d %d\n"%(*c,g) for c,g in toid.items())+" ".join(map(str,oldm))+"\n"+" ".join(map(str,done))
with TemporaryDirectory() as tmp:
    path=Path(tmp);(path/'m.cpp').write_text(cpp)
    subprocess.run(['g++','-O3','-mpopcnt',str(path/'m.cpp'),'-o',str(path/'m')],check=True)
    lines=subprocess.run([str(path/'m')],input=inp,text=True,capture_output=True,check=True).stdout.splitlines()
sets=[]; table=[]
for line in lines:
    tag,*z=line.split()
    if tag=='S':
        m=int(z[0]);sets.append(tuple(i for i in range(57) if m>>i&1))
    else:table.append(tuple(map(int,z)))
print("Coverage (has old named seed, has solved repeated class, anchored count, placed count):",table,flush=True)
print("Remaining after both filters: anchored, placed, up to reflection:",len(sets),sum(57-I[-1] for I in sets),
      len({min(I,tuple(I[-1]-i for i in reversed(I))) for I in sets}),flush=True)
res=[]; freq=Counter(); weights=Counter()
for I in sets:
    c=Counter(toid[i-h,j-h,k-h] for h,i,j,k in combinations(I,4))
    rep=frozenset(g for g,k in c.items() if k>=2)
    res.append(rep);freq.update(rep);weights.update({g:57-I[-1] for g in rep})
print("Remaining repeated classes, most supported:",len(freq),[(keys[g],n,weights[g]) for g,n in freq.most_common(24)],flush=True)

# Determine which remaining patterns provably have NO rank-one pair.
# With full rational 2-torsion the 2-Kummer image has dimension rank+2.
# Four independent rational images therefore certify rank >=2.
prid={-1:0}
@lru_cache(None)
def bits(n):
    assert n
    b=0
    if n<0:b=1;n=-n
    p=2
    while p*p<=n:
        if n%p==0:
            odd=0
            while n%p==0:n//=p;odd^=1
            if odd:b^=1<<prid.setdefault(p,len(prid))
        p+=1
    if n>1:b^=1<<prid.setdefault(n,len(prid))
    return b
def highrank(uv):
    u,v=uv;es=(0,u,v);basis={};gens=[]
    def add(a,b):
        # x=a/b²; use (x,x-u) squareclasses, with the branch convention.
        ss=[]
        for e in es[:2]:
            t=a-e*b*b
            if not t:t=prod2([e-h for h in es if h!=e])
            ss.append(bits(t))
        # Interleave the two bit vectors without imposing a factor-base cap.
        key=0
        for j,k in enumerate(ss):
            while k:
                z=k&-k;k-=z;key|=1<<(2*(z.bit_length()-1)+j)
        while key:
            j=key.bit_length()-1
            if j not in basis:
                basis[j]=key;gens.append((a,b));break
            key^=basis[j]
    for e in es:add(e,1)
    for i,j,k,d in sh[uv]:add(j*k,d)
    if len(basis)<4:
        for b in (1,2,3,4):
            bb=b*b
            for a in range(min(v*bb+1000,25000)+1):
                if gcd(a,b)!=1:continue
                n=a*(a-u*bb)*(a-v*bb)
                if n>0 and isqrt(n)**2==n:
                    add(a,b)
                    if len(basis)>=4:return gens
    return gens
def prod2(z):return z[0]*z[1]
high={g:W for g in freq if len(W:=highrank(keys[g]))>=4}
blocked=[I for I,R in zip(sets,res) if R<=high.keys()]
openrep=Counter(g for R in res for g in R if g not in high)
print("Certified rank>=2 among residual repeated models:",len(high))
print("Residual patterns with NO rank-one pair (anchored, placed):",len(blocked),sum(57-I[-1] for I in blocked))
if blocked:
    I=min(blocked,key=lambda I:(len(res[sets.index(I)]),I))
    R=res[sets.index(I)]
    print("Explicit pattern with fewest repeated classes all rank>=2:",I,
          [(keys[g],high[g][:4]) for g in sorted(R)])
print("Not yet proved rank>=2: (u,v), anchored support, placement support:",
      [(keys[g],n,weights[g]) for g,n in openrep.most_common(50)])
if len(openrep)<=250:
    print("All residual model keys not proved rank>=2:",[keys[g] for g in sorted(openrep)])
```
