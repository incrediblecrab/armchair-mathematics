```python
from pathlib import Path
import tempfile, subprocess, zlib, base64

# Put D-clearance 1 at every outer spoke endpoint and 2 at every inner one.
# It suffices that the outer pentagon realizes EVERY prescribed low-sign
# word and the inner pentagon realizes SOME low-sign word. Both statements
# can be tested using single Boolean matrices, without storing sign menus.
blob = r'''c-oCvOLL<>62IqDkZcVl#W*q8@l08W9CP|t&BZ5{q{JgO!C(Ti$Itof+bsdc^Vr?087#G=RzH8;%FVyhB3f<Y#BjxGv940N%)Of)v8u$rPl!ZaCzZS+)iO?tE7E%{t3+IJO4q;Ba#8lDb#lc7_NT?7PuV7sTvy)BriKNh5P4FUB1#MpfHlN9-+(M*=S?zAc;QM1cW&8Juc3YCnv*;C*bQtq-pSn9(PNd!O;s3gZ{a3g$+UQj<bmucJL8@*`pc$rT}JCoA=S>C?K+K(guIvw3r`944e4>=i{O>p8`lll!VjCVfD>~=#2+MD7qv9-*xab;ac)RHV(;sUu$t8-uZK33C%*9CNlgRR2qEFPHj|MQQIE%WV@r=WMzdBE+lrQ=BGd6;`%tHcgiuNuN_OBQD}$SE47_Vo)ajx~V&j9`?89yMvX8-lUahBaBy~Sn3Jb>rckT}ZLKgnk{|Exl+xlrhO&e}_Cxb!8`IH{(0dGY(P<G&W>G^zPz?O{m7RkYN$#j^ZfQ^<lyE)&y7;zGjRv~(PF&4+OQXy*$g<~yu?T>=tbli!JD?N#=4Crt#seOBpJx*~i^*r)4%)U%f?u3BztdCBB#l_6qv`*!fp-VLMFUA{z5M|$Z;Lo~T@e=IA!u5KEvsChTv8ogH-S`CiD;{$rngK%)?v_L*iNNcW9zP$-O}%^zMU;_<GPoV$Zj-PxgpNN6I2Z!XHw+FuVh46G`2h|KAHo)c=0F1z?xewqAI#xF?e80JZY*a4jk3JHZb=z<ke!vhC!TpW*up@sDGEJ;nm<HIK0!}Dw6#ky;&F0qdmPfvDyjAXh*x5?c(!Sh&>fvlEyY!XFaQIDJY_0UU;{lWam^jrX~*9&=^8I#1}v-+lhBwO@w!Oh+Qw~RQp+aB(L%`gVkB^m&{jcVx4=};#!FdRHcsjsBssEXl1Y<GIIVo8Y%FQ;3ON9w|C5Llk>*fRbf4lPD{xo{2$*#S1TyV>iA+yiFtL$q<CB-{Q-OqFpATt)kV`%v!eo&agbqRr1Oz5+HgFx43+q#*94h;e<fYsbdOFoE&MAI)&CZRnv_ZPCjzqC8dSQ)*C@`=AqID5)fn-fRYwj6~YP~7z#+(=b78(s8(vzf6=$2Y5juY1BU}VW&2W)%1g5#AtW)&V^aYVy~wE`=uv-mmjmGVvAMe6}5odfd$?}hnF*#@uio%<@lB_K7^fgSLiowW)+5FsIysOS|)X2o9lAluILE{NGnK4gH23D_y_!mhPF1l~;p|8VXHX-W(fwYHLZW+>|9V%zpAv!3CCUjz!)xB@!L8V03ED`h&Yv0hU5E!Q{v1p*O$QUyB@3=7C5&-*}Bt1&26P%yPB3gH@NzW_UI?WO5a*~1rB81SS9ejVEU0(tsUwcU@bSnUSDdoh-L!4k5xfCW_pSfvf6(1WlYL{>4d^)S8+3q90!8aP3l6gqHWec(`)`6{)F!NleE6wUeD)%_chWotLd3npFQ!z3z!JEUUE+Tj>3Nc3HL)<`q?gEW&XX{P^|G*_DHi|mU8dNS6*-9^BTqr^Lqd&+jbDA+6d-rcdij)UDTP{yaz9)BH*9Cy~f(_#7t9j1*Afazz|Ce>2$&Qu6T>Kk_r5tMo7*>(o;(4N6~{A@oBA{^gO2da?Wk8w>kJoTn5efw)*ZHm;lT^EPz%>Nd^Kc;giEg-AfEYX^dK+kW#XgLBMzbPGCS_!n$ov;$Us7sM^Um`97PVdZ+n&vIpn?FMe;7D+&NjpWNAjU566)d=JiTbyUu~cTjIO|;&0WAXPih8sdXff=In=T{bd_*}XXdt+W#FzP)(%-V#nY6W$WFB`;C)k%h+ITebc>2Y59w(+5<8VTiA;B$~%BT*@+Dey0JCwUbS(vgM*rLJnfU9%wB!?r4Vv-y@6f_lK6G`JcKm=fUu5cIn%*HLyZ)bH=C^V|SSQ7v?6$};hu3`(H+-krJxp?M!BhiyO%SOGnz+tI}N)LzHRcN{&%XF2H*sahhp&thTIA%^Mn3G9P0Kw_K9K`GlTzkNL%q@Aw<k08ER+n|LHHTu$#1>1b7Cy8p3&=l1zY2V;^?{Y2goQ$~HquuB;QfxgO7d0%2zPEjHDUtYG=YMbtvJqx@Ud#&QC(S!$KYhWe+AtDKqA&N*!K!Q*if_;4}(;ixPdlFHDW6+;ewofz=J_$BdnMlq7<84^J@UVHvV>%9e&V_`la(v_xhQ9gSU>J{DW0E7qb3S!JixNo7IXF45WfWzFxc>f<}KV`5}k`UTT8xQr2xK>l0Phm91e1{0?m#owUx~Tp>+AXrkJR>&|12g;H4~D}ut<62~nuuF>($>8>W>i^9v3e2wv6SkBWEWmk(3%+hzjgwwW%?uvgjgNwRZJcAo_PyUdb@dHGoDspDdk-v{(yu#8eECuMq98w*w%Q?o;!s@T1_|lIaWZ=i}Ibk<~RtLHKae$zR|1aVwl)=1+V%PZ!-#*ePsEOSvfK7uoiaF#=90%Pt0lNgCq(EQk-t)G<5uQGT2<Q-=#p_pi1w1<V2)eYU8hxYK+VePu*d7PJ_aI{(2^tf3U&dC<_g^M#_sGX=|Hvl{`vwk3bsIf9v)lN2JQJRmnzn8Q&VONuR!K3&NeX%YWgIkPM~yYyH601CxP&((Gg$D_c8<N0A4isLIXWrJRAptnK5AqyAz^jPUnN_Zje=VMXmw>@*Cm`<x(-|FMpr~pQcAvjewxgt<E|^Z*xdfAjSc{^tb53(%Lc4Q4bsD{&!}q__)*}CVAf0o&Z(&{qQFF}99^0KY=sq?i{6U{)b~rUn=`pz4xI5&HO427P!Bu;^-41agA%%4jY~zclW%2G<r^tv3iZEi9~)NrkQ6cLJ;#ALYhW@LxJ3aYR%`Z$o)`NIg4O56$bQ3*$zMCy1WKA}P*s2OYloFt*k9ck>*fzl*zDKj4!?I4k(}HizTH{rx}MF#v=G&v_7bXqfGn^lW5oc9^6`Ik;_b052)G5%+ct?bH_CM-YmSdTOnZ%KibhTS(<RY&Lv&9UwbXm0_sST0iuOZJ8>ML5`Hx$^#lomq=)V5y{0AC(dHud>uo|%ZzrGU$<Pl(jfbygM2C}r;7ef1_vt(2Dh*a-71>#E!hm_tb5>-1T(@%Rvfrb;5><j_?6sQ7rVhMsq6IStgRzoVg?wxVxx?A}DcX7wC#Q&&L2{$5O-_!gd7E(Y|;`3yU4Gao+K4X{dLW`|lUh0)q=wkjKh5VNN'''
lib=zlib.decompress(base64.b85decode(blob)).decode()
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;using M=array<U,24>;
struct R{M m{};int n=0;array<int,3>w{};};
using Chain=vector<R>;
int sizeOf(const M&m){int n=0;for(U u:m)n+=__builtin_popcount(u);return n;}
M flip(const M&m){
 M b{};for(int i=0;i<24;i++)b[(i+12)%24]=(m[i]>>12)|((m[i]&4095)<<12);return b;
}
bool sub(const M&a,const M&b){
 U z=0;for(int i=0;i<24;i++)z|=a[i]&~b[i];return !z;
}
M transpose(const M&a){
 M b{};for(int i=0;i<24;i++)for(U s=a[i];s;s&=s-1)b[__builtin_ctz(s)]|=1u<<i;return b;
}
void put(Chain&ch,R r){
 for(auto&u:ch)if(u.n<=r.n&&sub(u.m,r.m))return;
 ch.erase(remove_if(ch.begin(),ch.end(),[&](const R&u){return u.n>r.n&&sub(r.m,u.m);}),ch.end());
 ch.push_back(r);
}
void sortch(Chain&ch){sort(ch.begin(),ch.end(),[](auto&a,auto&b){return a.n<b.n;});}
Chain prod(const Chain&a,const Chain&b,int len){
 Chain out;
 for(const auto&v:b){
  U tab[6][16]={};for(int k=0;k<6;k++)for(U s=1;s<16;s++)tab[k][s]=tab[k][s&(s-1)]|v.m[4*k+__builtin_ctz(s)];
  for(const auto&u:a){
   R r;r.w=u.w;r.w[len]=v.w[0];
   for(int i=0;i<24;i++){U x=u.m[i],y=0;for(int k=0;k<6;k++,x>>=4)y|=tab[k][x&15];r.m[i]=y;}
   r.n=sizeOf(r.m);put(out,r);if(!r.n)return out;
  }
 }
 sortch(out);return out;
}
vector<string> keys;
string label(int i){return keys[i/12]+":"+to_string(i/2%6)+":"+to_string(i%2);}
int main(int argc,char**argv){
 int N=stoi(argv[1]),mode=stoi(argv[2]);
 ifstream ki("keys"),mi("mats",ios::binary);
 string g;int v;map<M,int>dict;int total=0;
 while(ki>>g>>v){
  if(g[0]-63>N)break;int j=keys.size();keys.push_back(g+":"+to_string(v));
  for(int p=0;p<6;p++){
   M a,b;mi.read((char*)a.data(),sizeof(a));mi.read((char*)b.data(),sizeof(b));assert(mi);
   int id=12*j+2*p;
   if(!mode){dict.emplace(a,id);dict.emplace(flip(a),id+1);}
   else{M t=flip(b);for(int i=0;i<24;i++)b[i]|=t[i];dict.emplace(b,id);}
   total++;
  }
 }
 Chain one;
 {
  Chain all;for(auto&kv:dict)all.push_back({kv.first,sizeOf(kv.first),{kv.second,0,0}});
  sortch(all);for(auto&u:all){bool dom=false;for(auto&z:one)if(sub(z.m,u.m)){dom=true;break;}if(!dom)one.push_back(u);}
 }
 cout<<"order <= "<<N<<" "<<(mode?"D>=2, some signs":"D>=1, all signs")<<" choices "<<total<<" single unique/min "<<dict.size()<<"/"<<one.size()<<endl;
 auto two=prod(one,one,1);auto three=prod(two,one,2);
 int best=577;array<int,5>w{};
 for(auto&v:three){
  M t=transpose(v.m);
  for(auto&u:two){
   int n=0;for(int i=0;i<24;i++)n+=__builtin_popcount(u.m[i]&t[i]);
   if(n<best){best=n;w={u.w[0],u.w[1],v.w[0],v.w[1],v.w[2]};if(!n)break;}
  }
  if(!best)break;
 }
 cout<<"two/three minimal "<<two.size()<<"/"<<three.size()<<" least closing pairs "<<best<<" attaining layout";
 for(int i:w)cout<<" "<<label(i);cout<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="all-or-some-") as tmp:
    p=Path(tmp)
    (p/"gen.cpp").write_text(lib);(p/"ring.cpp").write_text(src)
    for name in ("gen","ring"):
        subprocess.run(["g++","-O3","-std=c++17","-march=native",name+".cpp","-o",name],
                       cwd=p,check=True,stderr=subprocess.DEVNULL)
    subprocess.run(["./gen"],cwd=p,check=True,timeout=100)
    for n in (10,12,14,16):
        for m in (0,1):
            try:
                r=subprocess.run(["./ring",str(n),str(m)],cwd=p,capture_output=True,text=True,
                                 timeout=52 if n==16 else 14,check=True)
                print(r.stdout,end="",flush=True)
            except subprocess.TimeoutExpired as e:
                print((e.stdout or b"").decode(),"ring product timed out",flush=True)
```
