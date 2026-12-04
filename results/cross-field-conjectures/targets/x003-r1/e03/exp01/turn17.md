```python
from pathlib import Path
from itertools import product
from fractions import Fraction
from math import gcd, lcm
import base64, hashlib, shutil, struct, subprocess, tempfile, time, zlib

# One canonical tree for ALL shapes. The C++20 producer is the published
# turn-16 source; the only format change is to put the actual splitting
# coordinate on the tape. A separate executable checks the tape without
# invoking the producer's contraction, cap, length, Gram, or search code.
g85=r"""c-oCR{cqd2lE3G#P<yDKC{d0jCr;Kf9bgab+W^}hdd=Gc&nFc6iX~f?9epHDyxzb4W=Kk=Y<KUv8;Kl}!{K}n<%|DF^DwKUSey9Sd|jkfvYK8fz@qS9Rlsu`R_j8Agnn7ZMb!bV{3_`H$|_3p>IAethGc1=g3@(a6|vtTX%(;5MTe#^Db_ils>?K=Yq`IQ%Z(q#8sKv!Fw0oB#y31%0s1%l@dIeGo!cK(Gwp%#15W@>hg0_gcCW)qyWaso%V^^6<>Ei&#Cx13K)<%2Ygies^RkM!n?l2-AKB2k8Qs$F?D}S8jIQV>W=|%L<6hwC%Gd9;E!h=uRTnvQx4O0MXLQ?7h`YbYGOc{l;dz*{HMU})sN_KUsBb51K;(ph3*efSPcT7`)^(7@WJ}zaB+X(Su+?O`C6-ky5Yr|Twk4)nyAnw)_6Uok&8LGqK)bbUV%p<@nDm(ONfaKDGLsGNwwKY^(&0pA1S>8hJQAKdT37mm=F<l)XczdifoBBpF#Va0EgM@7wj2-EJ!oYe99BK93ms9VY~ZGop_`f}@n@-Lu>hXUF?_x-EY@Xtvf)nd<9L?b$M&df4G=aEqg1wRgxO+r&++E*9I>{<^tNN4Y?-xHw-;73d6;U@qVrP7-H#%@9qBz&jz*m4G0kDDAH?%C*9m>@$IvI#Csqq|LF6f8xF>n;m+4!q6KHJeGWiks;ZpZWLqZB92qpbzv932vZi*J!>iB=xS-d-F|7fbEk*iG9<}P2XZRiTjpg9sQn`#9-;ZV=(Gy?Tq#(FbVyjNs*p}{|#tQBt2->?llS8N5(H0nR5S*Bk*#O1RZsrus$Y1+YfMTDQxQEy=LneS121s-9{mP`G*T5DBYR&3Vu_`))cV%kbwFjw*&xJegnCjf5s=PLVPU|!N4$B@#+o)A2@N?{3lS56$a1icd{Y>DVSv+`~=-k_8k=}hhRJPTO4m~>?4E&vO%V>UEObKx;(1n=kB!gE{H3NpqVvV()6FlW!8jvftU+x9#cnV^@{r)V%foQ^c0fP(@!JzC;f%r@DHL##I&IL2nYa+{q1qU?n|*o}s5&+!y;Ibt+*hC=hHu)%<auyrF%(w&YBdeExz?l4y_<MI+sJkOrU^Bm3}fn%!1XpmKVHu2>8smQi~UH3v=(>$$oDZNHIV7|5s?i3y%lLq>V&{u@MD$qBCz9IAtpuon5-Il)6xBc{Cw<kcHvaK9B(sSXxY~jAT3-By>zSJXsx2Uxk0QwVW<obe?##B;aD!wq43zgU0xR`I+Zh#AevkQZtEDTuy3qxEOo?RI7g}t6)vqFLbYcq!^)`S1J3)!W6x&ukm5Ev#PqDNt*5pS0rK!?hX1xtav1%ekH3l+T5VRT47I3rMIeIeUuuejNdjh_M*x**d-cLjbIb&q0*=0-&z&R1z($L<MpmO#=H_g<c5&GLvf3l)6I>WnSnEE(d<&f?3?;}c*aISO8k?v^xb`6sPV*hgdjzub&^Jyb*im^jxXZZF7#NtQv3pK7a`2Yep`et?fqhJJX0hc!ZUtwuzbEP!?f&!~w;J7go$LOCUznTIY$)qCx!UL$(kOG`Lrd{l?H4Ls2y=lE#A6wETJaYP73s0Co_qmj@A;n5g;0pk2aOILIKS0Gji3(rz1xVM}6^pS?NprywGSAcT5qDzlGV><QXKt82^S3^yf=4|Fc_EvGMxst=FIs?(I>Sx5rDQ_jv630F_&_)@M@jImRIJC_CjQWYkGOmp)B1sK08c66PT{h4#qoIU`2t7jen$cGnMrnRGRwm5muY?wme-@a3ig|AteUoU)4w^<DD6sEFZu*%SAQEULW{}YD^gE$A$akVI4*V|w93>x@=iOiY<cRs%BLWmPgaN^p57HKmOp(qk&S)%8XC>4ER`l^Nk@PpT-|s$x1mJJa34=VpJw6A#IL6ZYZUl)52%Ao3#;BN}4@TL~+E#+6**8hm?|#5@j_qvd(HDHgMZpF%Ul%JH*LZ*k+{C`k!oCSv|Ed-K3k_UYuVp?Ypd-)aPHUS&&OxEP$>Ft1VKEKs3Q+K6YP#l!l^d+rP$I;B^vWLntc=|{PoHW~%&M4tn`+B6DlxC-YrlbQRAdbMLiD5oJdQJ(u6-y5L8CZlFOCJB19Lmx87WMw$rU_0j+jfKpE0lna4b`uv%S&<E+24VqM(fX>Ubf>JIK&UAW<j?1C*_1Ful420x`Wy7+9m+D513}Dj@?#C)F_~us)z>iks|^#iQ$iJ(4a=$(!(Bs8AR-6dF1wF(Z~Fhg?d)@lK_(ycEmjOr-1*?B&cMIqN~`kUpc!^`GF>CEK9dd;}VRJ67e8^XP*WQ&w>5mH8)(dhDYQCXdRd(53<SrWn*tOi3nu%0ULurWVdQNdWJ)w{d_m?hO#X{T~wO<gf?PPZS>h?Rr=>LKB{{q4B-fgJryHL61z?EucCqzd2ogHUrt6q`>INS$YWx8$=zREvFysq38Yq2_yz4$jUJ!Jri#8J)fc3r`{=V4%Nd@WHt9t=f7c<;P<!iVs$?=>wW^=7tu{D06`aAj|uVtjfYNTGNB7~rwnM=*bO_1W}v%j$cV=~tb<X~_)7L<2R;ORLj_&7i)p-v^KJO~Dr)25PEg{%2(?C!s2~XI3qs7MW2+qpbHyWaxr6FQj3;OPh#prICx_!fwbz5Ws3RXqE8c-^rspl(@1w_NVSzg!`{EiqLxXqEsA5-A*FsVVs36q@O}lf(HZk-7Bn0x|uk6&WswsMUD8|t3FI?{SD;M3qSP8L~BOsTKyI1QSUfCpdmX*4i_JT{pU?4AvToD-{@WdddXJGCOGCl9qeXC_|SKUPc+h&TQf|->bXl|p`RMsyCv@%LzaGGlCWp_UjxJxX!z45%{`DCW(oXDz&JgM#~=si}bVsFTzu|UPn0y~g0^CSSn2SgPbpvnT<`j2T*R_=biRBA5n%6@9#{KRUyEbN^}+WC4N33fJX=3_n;Nb1iC4)@r4Ih%V}Wnh;;lvcJ*yH)GA9)@UfY<|P{jz?@L5kz@jF^JYpAzjT-OF$<kpdY;+JSGiD4Gw^1N!qz!G?8%8?OYC$`!JryilhM&2FMBAy-b=6IRywlWG`QZM0hF;er_WYkid^*`oZr4W;Y%tLVnW-lXb!Kn2ddbWQKhb#44%ESDC8ZO5Oa*S&~Ekz9HjWhg^E2Z;r~lvR)}#la4oy`SEIF0QzOw7S@q4(FCIsu_HGtGIb1W5rTAcX?7z_y_)8SF@Qk3v8W5hQ@$_<vdS$y(W99*edSFXn{T}7U^8Ja#*4W%w&ttxYQ7n7r}h_Z$2-fW_P({g==B8h)<Aa0!F<jVGr|ob+#!N3=x;1BbjO%mi8;jdEn~k~b7S6hKvJ>h(*abKF`7lM=Ri2kCchoIsxWJVI#dv!EXYgre*^wc7=1JIH@x@#?KsT<QMZd~vFNbo%yh0MZJLEW%5SD|t1DuBg8$Ub&bnpb#%Itu_@C`|lJ6F9#X_b)%C?2(i}6N8`^|hYUdf)G4O%-f-Q?2&l_f>kpn5gl0M+*Im*bRIBBz@;y+LJ3ZP@SKpLn91qq`0zB{<fAXO>Rc)!pY=YF(jA9DfFlgtw`uJ?G9I1IvuhpqUb6w;;#sTtD()js6w#3aGLj<D>CxCO|&ciOql?l)7wp-PzZlyR!$aa?hQlLWF24NSMByPIbpx5Yn?1>7MgdUtuB`-%tJ3y|yXV3!Q(Y!6L2aQ_=p~d*YRRB$<d88{nH_#?z;>H10x^ffhdXqglicZHPq7jV0Vy1~4U)Oi^z#^w5gQbZU>}6^5=`EkqQQ{0=D2=T&l^YI1PBwc_{$p;w&Hn)|+*VkU*B_vsT|w1#qdseOhJu!5il&U3R_7nQbtjti|y0I*5oA`N}uhQHDLJkmbaVFqcGpKF*IfsfC!euL-!QLD8H(>@#Fy3}EP<rB*BtZ;{VrKP3jSN!TV1)N9?<OJzD*Xjlb?&0V2EY|pXs(lt8vxWvFT-q9d#Y+lttA@YNec>InDT6#ampk^GOB4_S6nUSf872U6jhg+`53}Y|8N%E~*hRczJgc*KY1jl;0Q0Os6`aU7<C;rMZUT5~6TA}4=N+WV{DdCq6CsTl{c63!;ytg+0o`Qq6rY1a-054dq+M|aaan;OvYkB`7#}Hr?x|nQIZ(QXvhu4m<nv+6nT-zamJX-`Y4?y`(Q7)QH}n@+O>Kx0&e4Yqtj{aFP41TGZ32kJ3*><C!ZZ+GO**?^*t@I7xNGG>y)Bg#Dkvym?4iMDFFg8mn%>qEem0x|KH$)1wTs6S?M0K>9;C@<LXlwbhV4y2WFnK7qOncb7*XJdM0nYrdcy<-qR5PSK9a}t*)^mgn{~<GC>?CLd;nO?2jJ~oU%O%uI+iUkc0cn5X~jc}eFK~yTv6w0uy-&1A5|hZW+r%+imM*HDAKvgqJbT26I~%abi<$Mp%#OdrqfI4^Xc*%Yu&(=xg;(W+ZIDF2Nk!;8^;2J852kXV0=12zh}Cz?b2=U!1t#M_{>$0A#1?<ZhGu5+1#JS&L{tMn0+#N-%0ZpOvj>{7|zJVf?7xjqY!_aXb2%=gFDL}!`r?a8mYM$j4h{=62A+{4&}WN;)d6X%U>YiAkk6?X>K+`{=E!|NjSBOfzTa9()%lM8-%??McI=BvIq0jP|4lIV0Lqh7EXOzwvKdZT=t=UI7)n>ID|Yf<IVw<1OE0j>2#0N@}E?#qeIoYWo;dkM)+xADHy!<PIP3+nC1NWCj@KE7t=_--mxVV+HKk#K<&9aRRLT?-~>xIn=LMfUXLNmV3$O8k!M?8KE0DOdhf*8De{inz$E?jTMd3fkAPsi*UP|J;M4Y6FLE<5)1$daAEqwKY>-nLdHhoo3?zIY;RAL%aC}a&rq>fwpq#^yz@YFFQGtnZFlZhgn3x7#N!jRXFc`EIfBTb<i}r^GHU6+=^rM<;!D|(lcv%~+>%77m3iXIPt2&y;6(s+gDxu{jORJKWiNA@{h^{v=UNCP8m>A=gkN8&l;%CbyLWwjf-YAg@SozckM&IFG$^f)8tgAcz9P`*#wn2dN5+sJisr7Fpe$@aX;YU23!5Kx|W3XV`DV(!UE#^&A@`3MxWZn(NvTfhoIb#$tzY2mJxTWLnio-!6?uKK>>)sJ@V}ewr&V2CL!{2{5zE4Hsm*WQkytL`{pfkA|{4zS6A6PeKocVwLDY!pnLL^{3?<79ZZiu8%<<G#>WqDurd4bPglkQ;B`I6e6^~Q5e6GeK$pF#I#K+4-RC%53<*L5|Sy#J^6eln4I0bT3?)v_fBcbhv~P7RR@aU5NG(@Ku&xx*}Aj#8;V^*1Vt)D@jLkFqA4mz+0Exqrh`$+c6p8C~0hYvQ&X8F@z+O1C^ha{UG^?PHy?#KL%E+Ku|4zdwt3U<&>#_^&-z;NqAD1VXIDrGRY(yqCG*%7?6yd;ek{(lGH00~49{JEcfRagebaOknWG3*4N)phr$|2ygO;%T-H(froU3eks5!Pb@BD@QqQaj9fQ2c5=%vP(b#2UnXD>sFYuN`WHw<n&RQp{qG+Q2q&myV*SXY?_b`lKl5mA_j-l66cfLg5*JzHUD4mrqQ6qFFCMu%f~C;+AKvQsv}%6jbf|8|6;WnsAENhA(YTMBx(fAwX#c>w;JxhqPcFM*wl3rLcPE_kN0o9LDGv^$KgzF<kYX1V6TdYak0I;xqt_pREL@Jq`T9jCoo{fR>#M2uR30>(Szj(4$O8GZQ^NCs1s_-_14}Wm<O8UuEsLHyPOw`5f1wZJtNNah)6auoPN=4Aw;RwKs1mLqTeU~jxxL-fodqvyVc)_53nrY-YKb_9;p&%bdJP%y_0@o0-;C(UcIfDej|?4pHM%{Fjt0#gNBgNz{3tO@^XXK2p6)GnBZR0fd@LI$;unrn{cogWaru!xw@{r-rOFeLEOb(+oXK6?U$sCfrJ;<TVrFDnA}fj*=i<VXiV1mF#qtl4n_sfX#jAO?8(kT45|&45&$Rh32%C+CX9=^|FF=*PX{8<zSH$6i={${}z;1-sLp}+AWjxVNki+OdbbdfW%F{l*>60eBA0T2^LH^!-d@0f@))Ocg9SV9c`(je$SH4bQKwX2gRLLO0jrac7Y2?6R>B`krrkPeBt{8qF?3}dih2tk{iZ?hU>=$tvSB<rGe#P=m+V&$Tyrkhj|Lb309=^SAIjC*N!bPhgW~+u6aK!%$VE}4F"""
g=zlib.decompress(base64.b85decode(g85))
assert hashlib.sha256(g).hexdigest()=="ea29fc370d1d891d56ef225bafbeaf394817f077fdef2545ce39353ee07d0a29"
key=b"bytes.push_back(65100+s.axis);"
assert g.count(key)==1
g=g.replace(key,key+b"bytes.push_back(s.mid+20000);")

CHECK=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
using I=long long; using Z=__int128_t;
using Vec=array<int,3>;
struct R{I l,h;};
using Box=array<R,5>;using VI=array<R,3>;
constexpr I U=2*576*64,D=1<<18,F=1<<26;
I floorq(I a,I b){assert(b>0);I q=a/b;return q-(a%b<0);}
I ceilq(I a,I b){return -floorq(-a,b);}
I sr(Z a,I b=1,bool upper=false){
    assert(b>0);if(a<=0)return 0;
    I t=sqrtl((long double)a/b);
    while(Z(t)*t*b>a)--t;
    while(Z(t+1)*(t+1)*b<=a)++t;
    return t+(upper&&Z(t)*t*b<a);
}
I sq(I x){return x*x;}
I mag(R x){return max(-x.l,x.h);}
R add(R a,R b){return {a.l+b.l,a.h+b.h};}
R times(R a,R b){
    array<I,4> v={a.l*b.l,a.h*b.l,a.l*b.h,a.h*b.h};
    return {*min_element(v.begin(),v.end()),*max_element(v.begin(),v.end())};
}
R k(R a,I n){return n<0?R{a.h*n,a.l*n}:R{a.l*n,a.h*n};}
R pt(I n){return {n,n};}
R divi(R a,R b){assert(b.l>0);
    return {floorq(D*a.l,a.l>=0?b.h:b.l),ceilq(D*a.h,a.h>=0?b.l:b.h)};}
Vec cross(Vec a,Vec b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
int dot(Vec a,Vec b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
Vec minusv(Vec a,Vec b){for(int i=0;i<3;i++)a[i]-=b[i];return a;}
Vec neg(Vec a){for(int&i:a)i=-i;return a;}
vector<Vec> L;
struct Test{int side;Vec v,w;};
struct Rule{array<vector<int>,2> group;vector<Test> tests;};
vector<Rule> rule;
void load(const char*name){
    for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++)
        if(Vec{i,j,k}>Vec{})L.push_back({i,j,k});
    for(int j=0;j<13;j++)L.push_back(neg(L[j]));
    ifstream f(name);
    for(int i=0;i<976;i++){
        Rule r;
        for(auto&v:r.group){int n;f>>n;assert(f&&n>=1&&n<=3);
            while(n--){int j;f>>j;assert(f&&j>=0&&j<26);v.push_back(j);}}
        auto &[P,M]=r.group;assert(P.size()+M.size()==4);
        for(int p:P)for(int m:M)assert(dot(L[p],L[m])==1);
        for(int s=0;s<2;s++){
            auto &v=r.group[s];
            if(v.size()==2){Vec a=L[v[0]],b=L[v[1]];assert(a!=b);
                r.tests.push_back({s,a,minusv(a,b)});r.tests.push_back({s,b,minusv(b,a)});}
            if(v.size()==1){auto &t=r.group[1-s];assert(t.size()==3);
                Vec a=L[t[0]],b=L[t[1]],c=L[t[2]];
                int det=dot(a,cross(b,c));assert(det);
                for(Vec w:{cross(b,c),cross(c,a),cross(a,b)})
                    r.tests.push_back({s,L[v[0]],det>0?w:neg(w)});}
        }rule.push_back(r);
    }
    int t;assert(!(f>>t));
}
// Only necessary constraints are propagated. All lower square roots round
// DOWN, upper ones UP: the shape coordinates are real, not grid points.
bool reduce(Box&b){
    auto &[a,f,c,r,s]=b;I w=U*U;
    for(int iter=0;iter<12;iter++){
        if(sq(r.h)+sq(a.h)<w || Z(sq(s.h))*w<Z(sq(r.l))*(w-sq(c.h)) ||
           Z(sq(s.h)+sq(mag(f)))*w+Z(sq(r.h))*sq(c.h)<Z(w)*w)return false;
        r.l=max(r.l,sr(w-sq(a.h)));a.l=max(a.l,sr(w-sq(r.h)));
        s.l=max(s.l,sr(Z(sq(r.l))*(w-sq(c.h)),w));
        r.h=min(r.h,sr(Z(sq(s.h))*w,w-sq(c.h),true));
        c.l=max(c.l,sr(Z(w)*(sq(r.l)-sq(s.h)),sq(r.l)));
        auto missing=[&](I x){return sr(Z(w)*(w-sq(x))-Z(sq(r.h))*sq(c.h),w);};
        s.l=max(s.l,missing(mag(f)));
        I d=missing(s.h);
        if(f.l>=0)f.l=max(f.l,d);
        if(f.h<=0)f.h=min(f.h,-d);
        for(R v:b)if(v.h<v.l)return false;
    }return true;
}
VI image(const Box&z,int side,Vec v){
    auto [a,b,c,r,s]=z;auto [i,j,k0]=v;I w=U*U;
    if(side==0){
        R x=add(pt(i*U),add(k(a,j),k(b,k0)));
        return {divi(x,pt(U)),divi(times(r,add(pt(U*j),k(c,k0))),pt(w)),divi(k(s,k0),pt(U))};
    }
    R delta=add(pt(U*j),k(a,-i));
    R t=add(add(pt(w*k0),k(b,-U*i)),k(times(c,delta),-1));
    return {pt(D*i),divi(delta,r),divi(t,k(s,U))};
}
I size2(VI a){return sq(mag(a[0]))+sq(mag(a[1]))+sq(mag(a[2]));}
struct Shape{
    Box raw,b;bool feasible;array<VI,26> v;array<I,26> eu{};
    array<signed char,976> chk{};
    unique_ptr<Shape> child[2];int axis=-1,split=0;
    Shape(Box raw):raw(raw),b(raw),feasible(reduce(b)){}
    void get(int j){
        if(eu[j])return;
        int s=j/13;Vec n=L[j%13];v[j]=image(b,s,n);I d=size2(v[j]);
        if(s){
            // For fixed other coordinates, the dual vector is affine in a;
            // its squared Euclidean norm takes a maximum at an endpoint.
            I u=0;for(I a:{b[0].l,b[0].h}){Box t=b;t[0]=pt(a);u=max(u,size2(image(t,s,n)));}
            d=min(d,u);
        }eu[j]=d;assert(d>0);
    }
    bool gram(int i){
        if(!chk[i]){
            bool ok=true;for(auto t:rule[i].tests){
                auto a=image(b,t.side,t.v),c=image(b,t.side,t.w);I l=0;
                for(int j=0;j<3;j++)l+=times(a[j],c[j]).l;
                if(l<0){ok=false;break;}
            }chk[i]=ok?1:-1;
        }return chk[i]>0;
    }
    Shape& at(int ax,int cut,int s){
        assert(raw[ax].l<cut&&cut<raw[ax].h);
        assert(axis<0||(axis==ax&&split==cut));
        axis=ax;split=cut;
        if(!child[s]){Box t=raw;if(s)t[ax].l=cut;else t[ax].h=cut;child[s]=make_unique<Shape>(t);}
        return *child[s];
    }
};
struct Q{
    int n;Vec c;bool outside;I row[7][3],h,cl=F,cu=F,sinu,chord;
    unique_ptr<Q> child[8];
    Q(int n,Vec c):n(n),c(c){
        int sum=0,m=0;for(int x:c){assert(x>=-n/2&&x<n/2);int u=max({0,x,-1-x});sum+=u;m=max(m,u);}
        outside=sum>n||sq(n+m)>2*sq(n);if(outside)return;
        I w=2*n;array<I,3> a;h=w*w;
        for(int k=0;k<3;k++){a[k]=2*c[k]+1;h+=a[k]*a[k];}
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
            row[4+i][j]=2*a[i]*a[j]+(i==j?2*w*w-h:0);
        for(int i=0;i<3;i++){row[4+(i+1)%3][(i+2)%3]-=2*w*a[i];row[4+(i+2)%3][(i+1)%3]+=2*w*a[i];}
        for(int i=0;i<4;i++)for(int j=0;j<3;j++)
            row[i][j]=row[4][j]+(i&2?1:-1)*row[5][j]+(i&1?1:-1)*row[6][j];
        // Let theta be the largest physical angle between the cube center
        // and a corner. Positive-scalar quaternion cones are convex; thus
        // the eight corner tests bound all points, including seams.
        for(int k=0;k<8;k++){
            I nn=w*w,ab=w*w;
            for(int j=0;j<3;j++){I b=a[j]+(k>>j&1?1:-1);nn+=b*b;ab+=a[j]*b;}
            I den=h*nn,co=2*sq(ab)-den;assert(ab>0&&co>0&&co<=den);
            Z t=Z(F)*co;cl=min(cl,I(t/den));cu=min(cu,I((t+den-1)/den));
        }
        sinu=sr(sq(F)-sq(cl),1,true);
        chord=sr(2*F*(F-cl),1,true);
    }
    Q& at(int k){
        assert(n<4096);
        if(!child[k]){Vec t=c;for(int j=0;j<3;j++)t[j]=2*c[j]+((k>>(2-j))&1);
            child[k]=make_unique<Q>(2*n,t);}
        return *child[k];
    }
    R projected(VI v,int j){
        R s={0,0};for(int i=0;i<3;i++)s=add(s,k(v[i],row[j][i]));
        return {floorq(s.l,h),ceilq(s.h,h)};
    }
    I upper(Shape&s,int j){
        s.get(j);I M2=3*s.eu[j],u=0;
        for(int r=0;r<4;r++)u=max(u,mag(projected(s.v[j],r)));
        I e=sr(M2,1,true);
        if(Z(sq(u))*sq(F)>Z(M2)*sq(cl))return e;
        // Enlarging the center projection to u and the norm to sqrt(M2)
        // is safe below the cap maximum: t*cos(theta)+sqrt(M2-t*t)*sin(theta)
        // increases up to t=sqrt(M2)*cos(theta). Otherwise use Cauchy.
        return min(e,ceilq(u*cu+sr(M2-sq(u),1,true)*sinu,F));
    }
    bool hull(Shape&s,int id,int atom=-1,bool positive=false){
        assert(id>=0&&id<976);
        if(!s.gram(id))return false;
        for(int side=0;side<2;side++){
            auto &g=rule[id].group[side];
            if(g.size()==1)continue;
            int poss[3]={3,3,3};
            for(int label:g){
                int j=13*side+label%13;s.get(j);
                I rad=ceilq(chord*sr(s.eu[j],1,true),F);
                for(int d=0;d<3;d++){
                    R t=projected(s.v[j],4+d);t.l-=rad;t.h+=rad;
                    if(3*j+d==atom){if(positive)t.l=max<I>(0,t.l);else t.h=min<I>(0,t.h);}
                    if(t.l>t.h)return true; // this sign child is empty
                    if(label>=13)t={-t.h,-t.l};
                    poss[d]&=(t.l>=0?1:0)|(t.h<=0?2:0);
                }
            }
            if(!poss[0]||!poss[1]||!poss[2])return false;
        }return true;
    }
};
vector<uint16_t> tape;size_t cursor;long long counts[8]={};
int idx,err=0,firstShape=-1;
int take(){assert(cursor<tape.size());return tape[cursor++];}
void walk(Shape&s,Q&q,int depth){
    assert(depth<80);
    int id=take(),type=-1;bool ok=false;
    if(id==65105){
        ++counts[6];for(int k=0;k<8;k++)walk(s,q.at(k),depth+1);return;
    }
    if(id>=65100&&id<65105){
        ++counts[5];int axis=id-65100,cut=2*(take()-20000);
        for(int k=0;k<2;k++)walk(s.at(axis,cut,k),q,depth+1);return;
    }
    bool vac=!s.feasible||q.outside;
    if(id==64000){
        int atom=take(),a=take(),b=take();assert(atom<78&&a<976&&b<976);
        type=4;ok=vac||(q.hull(s,a,atom,false)&&q.hull(s,b,atom,true));
    }else if(id>=170&&id<1146){type=3;ok=vac||q.hull(s,id-170);}
    else if(id>0&&id<170){type=2;int a=(id-1)/13,b=(id-1)%13;
        ok=vac||q.upper(s,a)*q.upper(s,13+b)<=3*sq(D);}
    else if(id==65000){type=0;ok=q.outside;}
    else if(id==65016){type=1;ok=vac;}
    else if(id>=65001&&id<=65013){
        type=1;if(vac)ok=true;else{int j=id-65001;s.get(j);ok=s.eu[j]<sq(D);}
    }else if(id==65017){
        type=2;I y=6*s.b[4].l-3*U;ok=vac||(y>=0&&sq(y)>=8*sq(U));
    }else{assert(id==0);type=7;}
    counts[type]++;
    if(!ok){if(!err){cout<<"FIRST "<<idx<<" "<<id;for(R v:s.raw)cout<<" "<<v.l<<" "<<v.h;
        cout<<" "<<q.n;for(int x:q.c)cout<<" "<<x;cout<<endl;firstShape=idx;}err++;}
}
int main(int argc,char**argv){
    assert(argc==3);load(argv[2]);ifstream f(argv[1],ios::binary);assert(f);
    vector<int> ends[5]={{0,72,144,216,288},{-288,-216,-144,-72,0,72,144,216,288},
        {0,72,144,216,288},{495,504,540,576,612,648},{432,468,504,540,560}};
    for(auto &e:ends)for(size_t k=1;k<e.size();k++)assert(e[k-1]<e[k]);
    vector<unique_ptr<Q>> roots;
    for(int i=-8;i<8;i++)for(int j=-8;j<8;j++)for(int k=-8;k<8;k++)roots.push_back(make_unique<Q>(16,Vec{i,j,k}));
    int seen=0;
    for(;seen<2560;seen++){
        uint32_t head[2];if(!f.read((char*)head,8)){assert(f.eof()&&f.gcount()==0);break;}
        assert(head[0]==unsigned(seen)&&head[1]>=4096&&head[1]<50000000);
        tape.resize(head[1]);assert(f.read((char*)tape.data(),2*tape.size()));cursor=0;
        int t=idx=seen;Box raw;for(int j=4;j>=0;j--){
            int d=ends[j].size()-1,k=t%d;t/=d;raw[j]={128*ends[j][k],128*ends[j][k+1]};}
        assert(!t);Shape s(raw);for(auto&q:roots)walk(s,*q,0);
        assert(cursor==tape.size());if(seen%4==3)for(auto&q:roots)for(auto&c:q->child)c.reset();
    }
    assert(f.peek()==EOF);
    cout<<"REPLAY shapes "<<seen<<" / 2560, rejected leaves "<<err<<", counts";for(auto c:counts)cout<<" "<<c;cout<<endl;
    return seen==2560&&err==0?0:1;
}
'''
# Universal root checks, independent of the integer tree. First-vector
# normalization preserves the product. If u=Re1,v=Re3 are orthogonal,
# 4||u||_1||v||_1 <= (6+2 sqrt(8)) by the two-column trace bound.
# The witnesses are u and v/s, so s>=35/36 is covered, including equality.
from itertools import permutations
sg=list(product((-1,1),repeat=3))
assert min(abs(sum(a*b for a,b in zip(p,q))) for p,q in product(sg,repeat=2))==1
assert (6*Fraction(35,36)-3)**2>=8
assert Fraction(55,64)**2<=Fraction(3,4)
assert Fraction(35,36)**2/Fraction(3,4)<=Fraction(9,8)**2
assert Fraction(3,4)*Fraction(3,4)==Fraction(3,4)**2
# KZ: a^2+r^2>=1; (rc)^2+s^2>=r^2. Basis sign choices make
# a,c>=0 even when one is zero; size-reduction ties are closed.
# Nearest proper signed permutation: choose the unit quaternion lift h
# maximizing |q.h|, then compose on the left with its inverse. The new
# scalar is nonzero. Comparison to the 90- and 120-degree lifts implies
# |q_i/q_0|<=sqrt(2)-1 and sum |q_i/q_0|<=1, including all ties.
rotset=set()
for h in product((-1,0,1),repeat=4):
    w,x,y,z=h;d=sum(t*t for t in h)
    if d not in (1,2,4):continue
    M=(w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y),
       2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x),
       2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z)
    assert all(t%d==0 for t in M)
    rotset.add(tuple(t//d for t in M))
proper=set()
for perm in permutations(range(3)):
    inv=sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
    for a,b,c in sg:
        if (-1)**inv*a*b*c==1:
            proper.add(tuple((a,b,c)[i]*int(perm[i]==j) for i in range(3) for j in range(3)))
assert rotset==proper and len(proper)==24

path=Path(tempfile.mkdtemp(prefix="kz-global-",dir=".")).resolve()
(path/"producer.cpp").write_bytes(g)
(path/"checker.cpp").write_text(CHECK)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
for name in ("producer","checker"):
    subprocess.run([cc,"-std=c++20","-O3","-march=native",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
start=time.monotonic()
args=[str(path/"producer"),str(path/"tree.u16"),"16","38","30000","160",str(path/"rules.txt")]
res=subprocess.run(args,input="\n".join(map(str,range(2560))),text=True,capture_output=True,check=True,timeout=185)
print("Generator:",res.stdout.strip(),flush=True)
for f in ("tree.u16","rules.txt","checker.cpp"):
    with (path/f).open("rb") as stream:
        print(f,(path/f).stat().st_size,"SHA256",hashlib.file_digest(stream,"sha256").hexdigest(),flush=True)
r=subprocess.run([str(path/"checker"),str(path/"tree.u16"),str(path/"rules.txt")],
                 text=True,capture_output=True,timeout=max(25,int(267-(time.monotonic()-start))))
print("Independent checker:",r.stdout.strip(),r.stderr.strip(),"exit",r.returncode,flush=True)
if not r.returncode:
    # Negative control: overwrite the first leaf of a COPY with an open
    # marker. The first shape is KZ-infeasible, but an uncertified leaf
    # must still make the proof fail. Use one shape only, with no trailing
    # records, to check that truncation is recognized as incomplete too.
    with (path/"tree.u16").open("rb") as f:
        header=f.read(8);idx,n=struct.unpack("<II",header);sample=bytearray(f.read(2*n))
    assert idx==0 and struct.unpack_from("<H",sample)[0]==65000
    struct.pack_into("<H",sample,0,0)
    bad=path/"negative-control.u16";bad.write_bytes(header+sample)
    reject=subprocess.run([str(path/"checker"),str(bad),str(path/"rules.txt")],text=True,capture_output=True)
    assert reject.returncode!=0 and "rejected leaves 1" in reject.stdout
    bad.unlink()
    print("Negative control rejected; complete tree and standalone sources:",path,flush=True)
else:
    # Exact targeted counterexample check if an independent predicate fails.
    for line in r.stdout.splitlines():
        if not line.startswith("FIRST "):continue
        v=list(map(int,line.split()[3:]))
        a,b,c,r0,s=[Fraction(v[i]+v[i+1],2*2*576*64) for i in range(0,10,2)]
        w=2*v[10];x,y,z=(2*t+1 for t in v[11:])
        R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
           (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
           (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
        def dot(p,q):return sum(i*j for i,j in zip(p,q))
        def cross(p,q):return tuple(p[i-2]*q[i-1]-p[i-1]*q[i-2] for i in range(3))
        cols=[tuple(Fraction(dot(row,t)) for row in R) for t in ((1,0,0),(a,r0,0),(b,r0*c,s))]
        d=lcm(*(v.denominator for col in cols for v in col))
        B=[tuple(int(t*d) for t in col) for col in cols];gcd0=gcd(*(v for col in B for v in col))
        B=[tuple(v//gcd0 for v in col) for col in B]
        C=[cross(B[i-2],B[i-1]) for i in range(3)];D0=dot(B[0],C[0])
        def sv(A,U):
            ub=min(sum(map(abs,v)) for v in A);bb=[ub*max(map(abs,t))//D0 for t in U]
            return min((sum(abs(dot(n,r)) for r in zip(*A)),n) for n in
                       product(*(range(-b,b+1) for b in bb)) if n>(0,0,0)),bb
        (P,n),pb=sv(B,C);(Q,m),qb=sv(C,B)
        print("Rejected leaf midpoint: B columns, det, minima, labels, bounds, product:",
              B,D0,P,Q,n,m,pb,qb,Fraction(P*Q,D0),flush=True)
        break
```
