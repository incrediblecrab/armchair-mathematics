```python
import base64, zlib, struct, itertools, tempfile, subprocess, time
from pathlib import Path
from collections import Counter

gen85 = r"""c-oa$ZExE)5dNND!K9cWR<c*MUIv7whhQtRkHhxSa|2moY|0j;=*6?^_`mNtQj+Z~EifQasMGOy_uO;G%hfw=;!Tq%Hi<UNywvq7n_is>%QD)Z3*xA%R9Rn$syfm6Ysp40&P7>NoWEA;!o*g^bzV-dno64`Gf}3hB8nA*9nlK!rS)afm`X2=N`mlq+I{;hi%6FfZR!BO5aY>;*z0sz#t)^co6@ky$3>$zwKk7MUc`B0YA@sBXm@P#@9&7~uTJ@0qMo!-?DPGvzk52!ID5*=)85B-@3e$wpoLwt!GL+5matE+oChHnv>Hfy4nuxb)nyac?13Gw7`bBP2f^-HbU2DDw#{|Io;JGh=u<;6vMoPEvu6H9hRtNM713<lt{eEr9G;WUQ>K!osyrU&rm7FUSPAQ~HHVX$i4l$Oa~IGyAj_QTC$E{14&QP$QdzM<N*)(cy!M)4%SDTiq65iNRcv&9=_38vN#py%x^K6&t6jU=(yBGJBU3$$YF9)iIZug;q8IFCCi)cYUt~1X^Ul;Brhr|G>u-MnSH~YB$;Y2=r-^X5Y6GYFp@TyM4n2W_&;TTXMX9?0%RG1S>7E=`LF!-hon2WCT5+2NvY+PKxJ?$66reaY%|+@~DHq8si*|@3<#U<Q2COb3_%$-QK@b)K_Apoqw#f4hi<-J!t)i`xPtm4Q#GHi!QpaEuEkGf}&k!%2pXew<h^=$UQ{~;W*m}0+FyGT6g;F|Mixeo3{FIhj#<O%TNOlR@+Cm1_!~kGmpP;teecE0`Wj!0uCERM+MvB~uQL@VsQF&1F`AbV}yPZynYaByIBIcZBceI7awJ)=48xg7D@OmOcVhSp@QBK_X`7GDNP&`kycpeUUJbU)zdKk_T(DVFs&I%cSeGCkPezTSDBR@{{#~<0B02yCdY1=`js0eaqa#sp0R+|me6|2^|C{!}C+X(VFSlg33;#-3tjQzz?Yblo_<B+>&1@frP7S9Txy@|Qm&I;lmI*dh=Nc*h>S=7^jfTlfjUg7D$COd6v;l(vE>gA=H5SRFYp0W~Plq`fL8<?pC6af@ZMy`;E_lzm9khw2|K_#WL@Evc+2iUO165hVYArScVC!M3yzb8-q0x#_WC)_M#mas_eHwXz{Sy-mwVBn>b4=*pBWMUUE%X#WByC;I58G?~%>W4yuF*RX~ec%kK_WZ^ELyc$4SS)?Zs&xK^#Da2OBj=&@9zV94y}p*0L0ikNe)-+fTP}G3^njqH0m$|Tn5Ju;8@AY^jKMq;tKlZvtCCgvtEvKUEzk0@Sm`PoB9~FABgC*!h(?`}l!%D?xV?3$BTj>^KBsJ1=1ozFtJmxSBQ2h%{=0Le5odPb$<p%YpOxMyj~IfBiVA5DO1B*y4IfF_OS$8VQblWlO{1czR_<~^O7>rNoQs{@yKLL0MGcY`fxVJw3q|cg&v`t9sN-=*4D>dXjO}jcy<<?^xjiW9HI;NRsuZ%3h_*VppfnxbAdy9F2an2S9K@@reE%NHEpPAYIxi%Bnufnbb*?@7HVfzcF1!`}Rg8gWazCB2WZ{KBbMe5|W3e8Oj2yor?bw2hPjs8f@TV`HjR;r70&NpjM&p-9-^s~tFWE5@30H*i<wwgIU~Hyi*F|jDYo!V~8_c~2wnA3yAm^>%gEZE>>CHQSuK36nt~mD1#M+7ONO|}Xtbbt316DzF6!w#%EW458vh}*)Z0b~-I2-8YeWOqJ4Z|?Bl1pcHhRI<r72WUdy$mXPM{T(gV>NQq2Td5kzJG-p7psvSG<LzB3xWV~Ip2<5+x<^y<36-8h1P$ze%$pTww^jiJ4Xx-L=MK?xpwI3*Smg=!N>pfCQ9RPB7>CbVR|h;@h&J|!%TV^*zwqQa5I(R2mU&^+djD4{}o()iSk9P|0{~uzV|n8*`Kh(m#~Mb4C*%`>^lDj1*hbPAlhIRV}XBT(B)KuCB>4L3pXFU0%GnWv``Qbmh=oGNMPF*^{9A69cMB=%@g)8%(JxfG-c!5>as?@2j)33PSb5Wy}QP_>Uw3yuVuzFc_!#boog?fPPYThSiO4=19X5BsD(rnBRgo~B5i!6?)gHr^_!DTry}hTS_IGh<;7{7B)rA61>t;C!3l^r{#7_rw6>n#P}~Ns8<xFY4t;4g+m1nBiV{&hc{e{KHv#(ACF$H1)v2%_nwuc9<M>JRm1HNI{H?sv_cJRvsfA7yO<j36H@v%Ho?0#Zr>e>_fLCl0RjQ(M95b;UBcWN88n``@Ws(qxk3dn^_7&pO+usI}1+F1GCj)D#Wq3#Gp6Bgtb@ea!D+Ki"""
old85 = r"""c-oy*J8r`;3?<_qGBmzTkxdtB;oiVKL4B1@8RM*-a*3>gw;)4mmDI<fWod8)5Tc)6UPy`*mIct#Ety8R4G0g~?_?71uLz2EH6m!@Fs20u!T9=2aEEYs2Y3+e-Z_fE72)d3`fTRBwuZI+9B^SN+}PQk^Ex&pQ|5;5g1qS<DTnvJ&!jjKpX`)WSxLG-@+*di81IOi!wbNLaywBCzPUD}&e1Tgwq&0OuWz&y9!6to!_hd`sgJFQMBu%|TM^MDlW8i^<s6YAT>T_u9N+ln4EH;P{q9LSxu1l%`j|(`N&AIWd2E&!I+Dfkez1L{eP1=UhcGV;>}w+~T;jbJT`X_O*Cx+=JIS`2S}%nMh8a$uolV9MgTy%*KMcGU!;s~%A&C8Jh)W-f?SExvN!67c{He8CfE4a0U-l6exunl-YKY&I83y?t8JTjejBkXQOuk+woOtv4)pGDt4?+x=K2{5vkdk_fWKtWz7=5k%0oDHptp"""
def unpack(s): return zlib.decompress(base64.b85decode(s))
def pack(b): return base64.b85encode(zlib.compress(b,9)).decode()
gen = unpack(gen85).decode()
a = gen.index("if(16*u+v==p)arcs")
b = gen.index("\n",gen.index("arcs.emplace_back(v,u);",a))
gen = gen[:a]+"""if(16*u+v==min(p,q)||16*v+u==min(p,q))arcs.emplace_back(min(p,q),max(p,q));"""+gen[b:]
gen = gen.replace('printf(" %d",16*u+v)','printf(" %d %d",u,v)')
old = {r[3:]:r[:3] for r in struct.iter_unpack("<3B17I",unpack(old85))}
assert len(old)==22
def le(a,b): return all(x & ~y == 0 for x,y in zip(a,b))
def minima(ts):
    ans=[]
    for t in sorted(ts,key=lambda t:(sum(x.bit_count() for x in t),t)):
        if not any(le(a,t) for a in ans): ans.append(t)
    return ans
oldmin=minima(old)
assert len(oldmin)==16

calc = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
using R=array<U,17>;
int low(U m){return __builtin_ctz(m);}
U a[16],b2[16],b3[16],full;
int n,u,v;
U expand(U m){U r=0;for(;m;m&=m-1)r|=a[low(m)];return r;}
struct Hit{U m;int l,r;};
void hits(vector<Hit>& out,U m,U avail,U*ban,bool B){
 auto dist=[&](int i){return (m>>i&1)?0:(a[i]&m)?1:(!B||(b2[i]&m))?2:3;};
 out.push_back({m,dist(u),dist(v)});
 while(avail){int i=low(avail);avail&=avail-1;hits(out,m|(1u<<i),avail&~ban[i],ban,B);}
}
unsigned char memo[65536];
// Result: 1=odd cycle, 2=free relative parity, 3=same, 4=opposite.
int residual(U m){
 auto&ans=memo[m];if(ans)return ans;
 U left=m;
 ans=2;
 bool first=true;
 while(left){
  U f=first&&(left>>u&1)?1u<<u:left&-left;
  U part[2]={f,0};int k=0;
  while(f){
   U nb=expand(f)&left;
   if(nb&part[k]){ans=1;return ans;}
   k^=1;f=nb&~part[k];part[k]|=f;
  }
  if(first&&(left>>u&1)){
   if(part[0]>>v&1)ans=3;
   if(part[1]>>v&1)ans=4;
  }
  left&=~(part[0]|part[1]);first=false;
 }
 return ans;
}
int profile(int A,int B){return !A?11+B:!B?14+A:3*(A-1)+B-1;}
R exact(){
 full=(1u<<n)-1;
 for(int i=0;i<n;i++){b2[i]=a[i]|expand(a[i])|(1u<<i);b3[i]=b2[i]|expand(b2[i]);}
 vector<Hit> A,B;
 hits(A,0,full,b2,false);hits(B,0,full,b3,true);
 R r{};memset(memo,0,full+1);
 for(auto x:A)for(auto y:B){
  if(x.m&y.m)continue;
  int p=profile(x.l,y.l),q=profile(x.r,y.r);
  U same=1u<<q,other=q<6?same<<6:same;
  if((r[p]&(same|other))==(same|other))continue;
  int k=residual(full^(x.m|y.m));if(k==1)continue;
  if(p<6&&q<6){
   if(k!=4){r[p]|=same;r[p+6]|=other;}
   if(k!=3){r[p]|=other;r[p+6]|=same;}
  }else{
   r[p]|=same|other;
   if(p<6)r[p+6]|=same|other;
  }
 }
 return r;
}
R C;
R transfer(const R&r){R t{};for(int i=0;i<17;i++)for(U s=r[i];s;s&=s-1)t[i]|=C[low(s)];return t;}
R trans(const R&r){R t{};for(int i=0;i<17;i++)for(U s=r[i];s;s&=s-1)t[low(s)]|=1u<<i;return t;}
struct Info{int freq=0,id=0,h=0;};
int main(){
 vector<R> old(16);
 for(auto&x:C)assert(scanf("%u",&x)==1);
 for(auto&t:old)for(auto&x:t)assert(scanf("%u",&x)==1);
 int tested=0,passed=0,id=-1;
 map<R,Info> surv;
 while(scanf("%d",&n)==1){
  ++id;for(int i=0;i<n;i++)assert(scanf("%u",a+i)==1);
  int cnt;assert(scanf("%d",&cnt)==1);
  for(int h=0;h<cnt;h++){
   int p,q;assert(scanf("%d%d",&p,&q)==2);
   u=p/16;v=p%16;
   assert(a[u]>>v&1);a[u]^=1u<<v;a[v]^=1u<<u;
   R r=exact(),s=trans(r);if(p==q)assert(r==s);
   a[u]^=1u<<v;a[v]^=1u<<u;
   auto check=[&](const R&t,int arc){
    tested++;
    for(auto&o:old){int i=0;while(i<17&&!(o[i]&~t[i]))i++;if(i==17){passed++;return;}}
    auto&z=surv[t];if(!z.freq){z.id=id;z.h=arc;}z.freq++;
   };
   check(transfer(r),p);if(p!=q)check(transfer(s),16*v+u);
  }
 }
 printf("%d %d %zu\n",tested,passed,surv.size());
 for(auto&[t,z]:surv){printf("%d %d %d",z.freq,z.id,z.h);for(auto x:t)printf(" %u",x);puts("");}
}
'''
P=[p for p in itertools.product(range(2),range(2),range(3),range(4)) if p.count(0)==1]
C=[sum(1<<j for j,q in enumerate(P) if all(x+y>=s for x,y,s in zip(p,q,(1,1,2,3)))) for p in P]
header=" ".join(map(str,C+[x for t in oldmin for x in t]))+"\n"
def compact_rep(line,h):
    n,*d=map(int,line.split())
    a=d[:n]
    edge=sum(1<<k for k,(i,j) in enumerate(itertools.combinations(range(n),2)) if a[i]>>j&1)
    return bytes([n,h])+edge.to_bytes(15,"little")
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    for name,src in (("gen",gen),("calc",calc)):
        s=d/(name+".cpp")
        s.write_text(src)
        subprocess.run(["g++","-std=c++17","-O3","-o",str(d/name),str(s)],check=True)
    lines=subprocess.check_output([str(d/"gen")],stderr=subprocess.DEVNULL,text=True).splitlines()
    start=time.monotonic()
    survivors={}
    freq=Counter()
    for n in (10,12,14,16):
        group=[l for l in lines if l.startswith(str(n)+" ")]
        total=passed=0
        for offset in range(0,len(group),400):
            batch=group[offset:offset+400]
            out=subprocess.check_output([str(d/"calc")],input=header+"\n".join(batch)+"\n",text=True).splitlines()
            tested,covered,distinct=map(int,out[0].split())
            assert distinct==len(out)-1
            total+=tested; passed+=covered
            for line in out[1:]:
                count,i,h,*t=map(int,line.split());t=tuple(t)
                freq[t]+=count
                if t not in survivors:survivors[t]=compact_rep(batch[i],h)
        print("order/bases/oriented reps/contain old/survive/cumulative survivor types/time:",
              n,len(group),total,passed,total-passed,len(survivors),round(time.monotonic()-start,1),flush=True)
        assert total=={10:25,12:811,14:11892,16:143867}[n]
    small=minima(set(old)|set(survivors))
    print("combined inclusion-minimal:",len(small),"old:",sum(t in old for t in small),
          "entry counts:",sorted(Counter(sum(x.bit_count() for x in t) for t in small).items()))
    # Fixed record for a new minimal generator: n, 16*u+v, 15-byte LE
    # edge bitset in combinations(range(n),2) order, then 17 LE row masks.
    newblob=b"".join(survivors[t]+struct.pack("<17I",*t) for t in small if t not in old)
    print("old minima retained:",[old[t] for t in small if t in old])
    print("NEW_MIN_B85",pack(newblob))
```
