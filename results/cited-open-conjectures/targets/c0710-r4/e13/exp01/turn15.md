```python
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import base64, hashlib, subprocess, zlib
import numpy as np

def unpack(s):
    return zlib.decompress(base64.b85decode(s))
def digest(b):
    return hashlib.sha256(b).hexdigest()
qraw=unpack("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G")
sraw=unpack("""c-kdc+qSAO3|!o=1#5*0QV`jIh$xDv|NmuY;(5vH>c+N7CX>n5boE+=rdR7n>ic~CV7*tgqt;KQ=`&euU_X@0OKA9<z6ruT*YxhS2H4-PLf;R!_4nHkt=F&60{lT}mb$zG&5z`3&~$UgH(|W2trqU--jHtB9sFR#4o=pMip~#Wk#o(AhnLjsqQt$MZg?rJ>}aPPF0i_#aJwG-Uc3L@uF9XCX@8>gtx)~!Z=L?X@l5voS|#qy*8yJBt62GZOAS}O;kBbaQVZY<*NwcwtDFdN(5-O&GTlzrFT7^^gV5xDn3!hE;>isDcY6+|FYimBSslI5DF?hfWDC~t8f%>mD_-7RR@~CjJI&yQwK?EDnk5&kt%~01A1O)*^UAdVFIQSvO<0H3Owp?zh*)_ZR<4`ym%$eW8&K|GmsJ>t({*85FulLb^dnU><9uBZTSL;0r|MA{X>(mA{@Aa9z8NO+*N2aWJuctC@Z-}E80KlXGQ;vuS84b-f*IIYm~~LsMOd^Jj*qqUS$bHc>DT>>n?lYnPA9(t-QO&0VEN}8{I!GO&9&q7dJBWg<sIl|J|n`L6t^2by^v0TO^WHme091a7e?^<!Vc4yX(c@3T0gE|sT-6LBg{@;X@n=NEzifxE!IE36nR3C9p?o%?N}6*=?bZs;UCl~Fl;~j<H&y14K_WrLJX?`J}P*v*-TzqM4%YCk))>)c!--{90rO5msepjgpXT30xcacudeVtK26LFqI{ArPs>SYUU9i`%S)S^@bLW&*_6dB>`XOt;P7-m3o9s355&A^pTfx7>$5V0B!3E19EK;e)L;L^_wD%Pnj2gwrzNb;_v0cdFH2w`8H=EoV`p0-BL-Yt2IH3_0}f$dohe^<Epq3pGi-uyghgK>oA`#|J+OWZJNmyh-S`6jb5x%Z4AV=RB1dMOKmpqXs~6WIBqPv7PAC<}C-B)^M&J<X1SXCB2<x3kRGc@WPGO&f)$+M2Jv~3M-;g!Dv?5zwf!>gQWw8Fba$|EO+w`>Gp63;D?okWm#m@p)gus>2dsgnNx<?%up?tS^|MF(2rV(~0^H*i0+461;%VAvTSpl?Y41Z9%Ra7UTIpMHW+Ae<(Yh8g-oxT@_$;P+Tt?Kj@md$<`YsRnAjX2G~gjQ4prdw76_tK(&qTZ1sK}>~uNpVeugK3B5XPoS^5-;?VD<WV-M?@ehj%#4>{JaKcalE4*jdXbrx>2A;4D${zOjeC=ZpQFM(Cw%r|9D45dlmQ=U%tPAZg~+n3cg@%$EXY49v}Ft6Th$%6~mXqYgCY4kS_-NReH3+2}Vp6WCkf}$3Eg$m2SGR08<6~9K4Yn3NTxGD1_#UU4hKTS;6%H?p21JWZ3bdqG}C$mmR@!ZrcZTmLGer8O7gOYW}uAx4PwYXGAP%25D|ZIxyhB9)M~Dh#}4ic!?$Zk(+E^jT~7!PZhFoxeG+NyG!hkccoe7We(`fpFPh?13S&qJ(S(dO=R@J9anS@=8Cd=NFzv*7b7i(r}ToZM>U1z9U1wbm+m$%qY<hjDkVJjs3|tymkQCoqawD+nQDPmFH~7D0Q1JLZ@Ohoz2i^<|8dzNYo>n(w*BZ1oJYxw{37NnMfgET{vp;YPAjumG-Az;u=WmlheuKMMjg%6iEtr0QFWv&*Uj}m_Q005-(c-zPoTp2Av09BH@)`pRtCF0v6B|hw=`Woyp`$73CIb=fSu!b2XdkU=NQ@F{R8j#{E=oqKR?3e*kPJpQ16Bw0N>i-6HM#v)-NieC+mk`Z)+nj=tS`Gqbwg4#7qbD5tvck&P<E16JnMAtekGZe^i{&Bk;)^89WTQ#d)qkpmkfQ*WiT8a_R+@C5sDo{3ywow@qau@Y@<_vG)q+yN7l_=gQjw`>Gm+8Ozg%&e#ptO83>@6`3thS7wT1J%JgDdSbRO>Pb1t;WV{cj0X`96gPa&uQz4{a=?xsWp|Doo$o+qP|jedw4A}iO*?Zeo0%JSetlGi-vU3Hp3lHcRKVi>HEeVSmJC^fGwD~0FlF5muNM6xK>66w<8FKfMmpSH+!cooDDvZu6jV>DK<xik$}e$(or6(zf1H3N^s-gDK8x4D+ae7W>_`e>N1PUJu4MZg&=U3YTWN6zB$z%wW33PG4|J4InKk`4tUJ+;-~a5qptnZ9by5HcTG7MmCZB)`Auk`L*{}7hw23mMTUkx^_WCNr&K|$q)n9I~VI~f#&tDF75jSoK71oZddqUS1y6uRBm?Tc|9ygVE58KL7HzTn}?Z^8Z+9QO8`XXiJgvmkZV1omgd6#0xu)r{=ku6xr-b!MjR2G%yVGSILv>3ro=<j+c@(Mi>&>`iMLHR_oI4NygR*lg8q-v1gFl#uNeBW^L;*W5pT0&IT;+A;dF-^$7PU&HmcQ|c->Yy}|yc-R+X*#Ys(V++CkznqmIrNX=Au@sG6sQF|+&91~<Hs45yOqd(JI%x)-R-4xc|#91yygZz!H-e79_vuo-DQH#yiBCi`te1orX9YO5e~%67GyCoB+o0|W4i;VbpvJVL>;`qr-8|FuP{8>L94K=yP{KXv#ZoLshogz)!v}i>i)*{Z8hGZ@uK5hxN+UyxfM3&2QzIpJi)zufa(ZKC=gr)Wde2Dp)*F^WeN0H%uB0_b|URzH^97r?p2nvg~qV`v_ZWG8DiowAb*4k0`fJMo}ndz82HyYA}|_uGr)R#?3lJ{UV+VchaPPu4|IR;*pcnPoX~{eRg)*^j9Myzc>}!<T*vAwSj9hrTO5{y*%;qrt-11r7^W9kbQ~y2T_UQKk>P`C8phv#iJs_83%X=H1LuhLFXqFOP+fzgj5xUh=lysC!h7TwcQO7AOjg`sdDS4}_Vr0x)Ptfh-GC?3#&Qo0kjhMG;IRxHfr(5RWI64ip9;B$>M)#$w8s`Zh7+VYA|LZynij+~Ubqp(U?S}Wx+k!W>JUkZdWo`<o541%z&uHI{Gq7kV927T+~v*ByT3q3ZTz7>Zd4l(27vADPPM3Fr)UE+-qhI9(I5#e$ByIPx`V!wbq7w~t8Vn7SfUnOUi8SXANC>$MbQuFL11Rx8)!l_V}UyL`!l+BEN+<fcBc-i#>Ag7SJtEeO>adO%nMDLPX5BI;iVEbpRmSq01G*85JAtdG#5Iw`ax-t%>SSP%F}=t;vnWlsvObpHkXO(EUIrnzOQC<!+d&j^fh#L2V4q;>}+$?nxiJ*Z3`=OHD0k+Bh;P6Bv9u_Tn}BHUT7-BbcQLQU)E9gcMIMe4ijm!<hHg(5Vp{tL9Wop1I%393>$QIXrUF{8?win8&>-F#=X<eyAU4fDOj}9^DE6($9nm+`t*2x1`{WPZ`p;E7=!@SS5)7@pH2{ND|B8aNbQG$135sH7Kub6K8OsuPqaByn!6FO8$=0tXNW&un5&VZ(IP$w1X%Rc4a{(k|0f!8;S`fm8SW+<rM=rX6we%;GziP;O6VFV%8r^ajiOM&oXy{jR0`s3ML(OW^G(3hJ^CYShFRz=sh%9Pad~prlP7S66JfGI);i3>7;Y#RyJW%1Ne}BMm|XOztg#;*p%C1S>K1TRJ-sSTmiJeMevxBxR0tMOS|d}oq-ol5kuQlDoiS7U1L=@ZQ1@ghW?{k!boFj{&|K`DXfDRQ0JfATbk$JYsGlBhq{@ypGMgOF>wst+kyAfZE0|V1pw_|x(}bbg->eZ$m|i`GyR6OS4h#9YGTX(yl^u$7#q?JVtME|ou<423gXlrI+4t9*5JEGrJ3PQkVz^=|5tj${<!J(g`RM^{hUh_+ZEkn;ZUptsA$93j;`u_oSOxtr!pR>$T&1vKL)8Sn`uwVZ?6Lm9ug!=x2GEZ*cnfAT-8+<(VGnmi*goIE!-1e_y85wM-cCSWu$}Rx9q%$^d9yo6&4a23(#$=2B}~gTRvj-uU|HR9S~lDnD!sZ>l{HT=(tW0E)=+(z(MEIx3;H>r^A~CHKhn=31OJ;*QecWqpoJtf6121lmU$tPyB<B!$}sEcIP$HmpddXH)QEr=iyo7j?gb$@JQf+W1ST!;WGqyrv$XDoY4aQ$6{V*$<~2e!G+P6%h$J*2#6>mH8>*Yq4i%<yeZ%`(rRD7z9`P-#rt0gA{mX=z!ih1J+g?~bsA{fHOgdu11YsX<Pi}EhJqOLdJkZ(Q2z^k`yMel)bA$HtGwfJ_D4_tih(;BJqysg(onNR9za#VtvcUk~HKr&p>;gTY@s=jUwx|Deorn8N0806b`xL7dj<$$W`UfTn#cuqfZ-O7d9$V-QbiIC2Cd*p-A6<V&S7K)<dHi)i7lYVDu05Zn0x`^wqh{_;t+GR|22ABiJxVLg+ADXryLJj}Cpq4@8z<E*FoHzR%n^t40~pwnU!t6r)+VM6w0!|xihh)!M{f&EH2zM)LXFJm&f+>lqq>&|Ugck)ZFG0K5qb|~v%~s9A5VKAmR)ZjZsG}0o;tl;6V-_Kv+Rns6YWwUWRvWvDlsD%F8B~0u^sw_lQrPyq<Y{kai2exAs^`DCf2Cs>WqrholS<0zo{EULsnPJ@7qE(gr%le;M)@U&D8BF94_`RiEqwtW~*aQb9YMr+jKA~L&HCoZwu9$(*KwILq!u=-B5MZf85-(7evWD(f=567-Hh?hLvfCe?l~3)x9hG*x*dfLN~<RH?JS=ux)k`x;%`SM}UN-)nK5#{V2vQ{)RMg5K3rZXOk<;w%fF1R(MdT(0zGog|#m$)M?0NuM9i{%y07cBK6&&9Rtg+Pgl~4ZUk-&*%p-*Zug|LWnNis80DB=d2+y)8%+1mlNl<@+8j!#XqMEi=K9BzuwDOf3Um||l!GI7(8lJzLVs~ocL9sa<0LF}>KhoNo`GR2t-*5f?TO4fuD^lu52Hl>19HnHcm""")
assert len(qraw)==226*3 and len(sraw)==959*6
assert digest(sraw)=="b3071ffe386fe8fe49f2f686643c7109108a11f1507553aa9810a65aaad61010"
extra=[(0,5,21,30,34,41),(0,7,11,20,25,41),(0,5,13,20,33,54),
       (0,5,24,33,38,54),(0,2,26,33,35,51),(0,4,14,34,39,52),
       (0,13,27,31,38,53),(0,2,9,19,23,26),(0,7,21,34,41,51),(0,1,12,13,22,40)]
qs={(0,*qraw[i:i+3]) for i in range(0,len(qraw),3)}
ss={(0,*sraw[i:i+5]) for i in range(0,len(sraw),6)}|set(extra)
def placements(shapes):
    masks=set()
    for s in shapes:
        for t in (s,tuple(s[-1]-x for x in reversed(s))):
            for h in range(1,56//s[-1]+1):
                m=sum(1<<(h*x) for x in t)
                for j in range(57-h*s[-1]):masks.add(m<<j)
    return masks
qcl=placements(qs);scl=placements(ss)
print("Standalone input: quartet, sextuple shapes / placements",len(qs),len(ss),len(qcl),len(scl),
      "no historical quintuple, octuple, 19-adic, reciprocal or uniqueness clauses",flush=True)

# Independent search: no fixed last index, no optimized endpoint ordering.
# For every forbidden set and each choice of missing element put its bit in
# the combinadic slot of the remaining elements. Choosing x bans a future
# vertex exactly when x completes a previously missing (k-1)-subset.
cpp=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std; using U=uint64_t;
int C[58][6],idx[14],spanmin[14],ns[5];
int subs[5][1000];
vector<U> T3,T5; unsigned long long nodes[14],total;
FILE *out;
void rec(int k,U mask,U avail){
    nodes[k]++;
    int lo=0;
    for(int j=0;j<k;j++)lo=max(lo,idx[j]+spanmin[k-j+1]);
    avail&=(~U(0)<<lo);
    while(__builtin_popcountll(avail)>=13-k){
        U b=avail&-avail;int x=__builtin_ctzll(b);avail^=b;
        if(x+spanmin[13-k]>56)break;
        if(k==12){U m=mask|b;total++;if(fwrite(&m,8,1,out)!=1)abort();continue;}
        U ban=0;
        const U* a=T3.data()+C[x][3];
        for(int i=0;i<ns[2];i++)ban|=a[subs[2][i]];
        if(__builtin_popcountll(avail&~ban)<12-k)continue;
        const U* h=T5.data()+C[x][5];
        for(int i=0;i<ns[4];i++)ban|=h[subs[4][i]];
        if(__builtin_popcountll(avail&~ban)<12-k)continue;
        int old[5];copy(ns,ns+5,old);
        for(int j=4;j>0;j--)
            for(int i=0;i<ns[j-1];i++)subs[j][ns[j]++]=C[x][j]+subs[j-1][i];
        idx[k]=x;rec(k+1,mask|b,avail&~ban);copy(old,old+5,ns);
    }
}
int main(int argc,char**argv){
    for(int n=0;n<=57;n++){
        C[n][0]=1;
        if(n)for(int j=1;j<=5;j++)C[n][j]=C[n-1][j]+C[n-1][j-1];
    }
    T3.resize(C[57][3]);T5.resize(C[57][5]);
    int nq,nsx;cin>>nq>>nsx;
    for(int &x:spanmin)cin>>x;
    for(int row=0;row<nq+nsx;row++){
        U mask;cin>>mask;U q=mask;
        while(q){
            U b=q&-q;q^=b;U w=mask^b;int j=0,r=0;
            while(w){r+=C[__builtin_ctzll(w)][++j];w&=w-1;}
            (j==3?T3:T5)[r]|=b;
        }
    }
    out=fopen(argv[1],"wb");if(!out)return 1;
    ns[0]=1;ns[1]=1;subs[1][0]=0;idx[0]=0;
    rec(1,1,(U(1)<<57)-2);
    cout<<"complete 13-masks "<<total<<"; nodes by chosen size:";
    for(int j=1;j<=12;j++)cout<<' '<<nodes[j];cout<<endl;
    return fclose(out)!=0;
}
"""
bench=[sum(isqrt(1+24*i)**2==1+24*i for i in range(n)) for n in range(58)]
def span(limit):
    return [0]+[max([k-1]+[n for n in range(6,limit+1) if bench[n]<k]) for k in range(1,14)]
def inds(m):return tuple(i for i in range(57) if m>>i&1)
def capfilter(pool):
    for h in range(2,12):
        for r in range(h):
            line=tuple(range(r,57,h))
            for n in range(6,len(line)+1):
                c=bench[n]
                for j in range(len(line)-n+1):
                    m=sum(1<<x for x in line[j:j+n])
                    pool=[w for w in pool if (w&m).bit_count()<=c]
    return pool

with TemporaryDirectory() as d:
    p=Path(d);(p/"check.cpp").write_text(cpp)
    subprocess.run([which("g++"),"-O3","-march=native","-std=c++17",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
    for lim,seconds in ((52,85),(0,135)):
        print("Independent traversal, short-cap limit",lim,flush=True)
        data="\n".join([f"{len(qcl)} {len(scl)}"," ".join(map(str,span(lim))),
                        *map(str,sorted(qcl)),*map(str,sorted(scl))])
        try:
            subprocess.run([str(p/"check"),str(p/"masks")],input=data,text=True,timeout=seconds,check=True)
        except subprocess.TimeoutExpired:
            print("Incomplete independent traversal at limit",lim,flush=True)
            continue
        masks=sorted(map(int,np.fromfile(p/"masks",dtype=np.uint64)))
        assert len(set(masks))==len(masks)
        if lim:
            masks=capfilter(masks)
        print("Remaining",len(masks),"digest",digest(b"".join(w.to_bytes(8,"little") for w in masks)),
              "examples",list(map(inds,masks[:4])),flush=True)
        if len(masks)<=2500:
            print("Replayable residual sorted little-endian uint64 zlib/base85",
                  base64.b85encode(zlib.compress(b"".join(w.to_bytes(8,"little") for w in masks),9)).decode(),flush=True)
```
