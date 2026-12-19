```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod
from tempfile import TemporaryDirectory
from pathlib import Path
from shutil import which
from time import monotonic
import base64, hashlib, random, struct, subprocess, zlib
import numpy as np

start=monotonic()
def unpack(s): return zlib.decompress(base64.b85decode(s))
def sha(b): return hashlib.sha256(b).hexdigest()
qraw=unpack("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G")
sraw=unpack("""c-kdc+qSAO3|!o=1#5*0QV`jIh$xDv|NmuY;(5vH>c+N7CX>n5boE+=rdR7n>ic~CV7*tgqt;KQ=`&euU_X@0OKA9<z6ruT*YxhS2H4-PLf;R!_4nHkt=F&60{lT}mb$zG&5z`3&~$UgH(|W2trqU--jHtB9sFR#4o=pMip~#Wk#o(AhnLjsqQt$MZg?rJ>}aPPF0i_#aJwG-Uc3L@uF9XCX@8>gtx)~!Z=L?X@l5voS|#qy*8yJBt62GZOAS}O;kBbaQVZY<*NwcwtDFdN(5-O&GTlzrFT7^^gV5xDn3!hE;>isDcY6+|FYimBSslI5DF?hfWDC~t8f%>mD_-7RR@~CjJI&yQwK?EDnk5&kt%~01A1O)*^UAdVFIQSvO<0H3Owp?zh*)_ZR<4`ym%$eW8&K|GmsJ>t({*85FulLb^dnU><9uBZTSL;0r|MA{X>(mA{@Aa9z8NO+*N2aWJuctC@Z-}E80KlXGQ;vuS84b-f*IIYm~~LsMOd^Jj*qqUS$bHc>DT>>n?lYnPA9(t-QO&0VEN}8{I!GO&9&q7dJBWg<sIl|J|n`L6t^2by^v0TO^WHme091a7e?^<!Vc4yX(c@3T0gE|sT-6LBg{@;X@n=NEzifxE!IE36nR3C9p?o%?N}6*=?bZs;UCl~Fl;~j<H&y14K_WrLJX?`J}P*v*-TzqM4%YCk))>)c!--{90rO5msepjgpXT30xcacudeVtK26LFqI{ArPs>SYUU9i`%S)S^@bLW&*_6dB>`XOt;P7-m3o9s355&A^pTfx7>$5V0B!3E19EK;e)L;L^_wD%Pnj2gwrzNb;_v0cdFH2w`8H=EoV`p0-BL-Yt2IH3_0}f$dohe^<Epq3pGi-uyghgK>oA`#|J+OWZJNmyh-S`6jb5x%Z4AV=RB1dMOKmpqXs~6WIBqPv7PAC<}C-B)^M&J<X1SXCB2<x3kRGc@WPGO&f)$+M2Jv~3M-;g!Dv?5zwf!>gQWw8Fba$|EO+w`>Gp63;D?okWm#m@p)gus>2dsgnNx<?%up?tS^|MF(2rV(~0^H*i0+461;%VAvTSpl?Y41Z9%Ra7UTIpMHW+Ae<(Yh8g-oxT@_$;P+Tt?Kj@md$<`YsRnAjX2G~gjQ4prdw76_tK(&qTZ1sK}>~uNpVeugK3B5XPoS^5-;?VD<WV-M?@ehj%#4>{JaKcalE4*jdXbrx>2A;4D${zOjeC=ZpQFM(Cw%r|9D45dlmQ=U%tPAZg~+n3cg@%$EXY49v}Ft6Th$%6~mXqYgCY4kS_-NReH3+2}Vp6WCkf}$3Eg$m2SGR08<6~9K4Yn3NTxGD1_#UU4hKTS;6%H?p21JWZ3bdqG}C$mmR@!ZrcZTmLGer8O7gOYW}uAx4PwYXGAP%25D|ZIxyhB9)M~Dh#}4ic!?$Zk(+E^jT~7!PZhFoxeG+NyG!hkccoe7We(`fpFPh?13S&qJ(S(dO=R@J9anS@=8Cd=NFzv*7b7i(r}ToZM>U1z9U1wbm+m$%qY<hjDkVJjs3|tymkQCoqawD+nQDPmFH~7D0Q1JLZ@Ohoz2i^<|8dzNYo>n(w*BZ1oJYxw{37NnMfgET{vp;YPAjumG-Az;u=WmlheuKMMjg%6iEtr0QFWv&*Uj}m_Q005-(c-zPoTp2Av09BH@)`pRtCF0v6B|hw=`Woyp`$73CIb=fSu!b2XdkU=NQ@F{R8j#{E=oqKR?3e*kPJpQ16Bw0N>i-6HM#v)-NieC+mk`Z)+nj=tS`Gqbwg4#7qbD5tvck&P<E16JnMAtekGZe^i{&Bk;)^89WTQ#d)qkpmkfQ*WiT8a_R+@C5sDo{3ywow@qau@Y@<_vG)q+yN7l_=gQjw`>Gm+8Ozg%&e#ptO83>@6`3thS7wT1J%JgDdSbRO>Pb1t;WV{cj0X`96gPa&uQz4{a=?xsWp|Doo$o+qP|jedw4A}iO*?Zeo0%JSetlGi-vU3Hp3lHcRKVi>HEeVSmJC^fGwD~0FlF5muNM6xK>66w<8FKfMmpSH+!cooDDvZu6jV>DK<xik$}e$(or6(zf1H3N^s-gDK8x4D+ae7W>_`e>N1PUJu4MZg&=U3YTWN6zB$z%wW33PG4|J4InKk`4tUJ+;-~a5qptnZ9by5HcTG7MmCZB)`Auk`L*{}7hw23mMTUkx^_WCNr&K|$q)n9I~VI~f#&tDF75jSoK71oZddqUS1y6uRBm?Tc|9ygVE58KL7HzTn}?Z^8Z+9QO8`XXiJgvmkZV1omgd6#0xu)r{=ku6xr-b!MjR2G%yVGSILv>3ro=<j+c@(Mi>&>`iMLHR_oI4NygR*lg8q-v1gFl#uNeBW^L;*W5pT0&IT;+A;dF-^$7PU&HmcQ|c->Yy}|yc-R+X*#Ys(V++CkznqmIrNX=Au@sG6sQF|+&91~<Hs45yOqd(JI%x)-R-4xc|#91yygZz!H-e79_vuo-DQH#yiBCi`te1orX9YO5e~%67GyCoB+o0|W4i;VbpvJVL>;`qr-8|FuP{8>L94K=yP{KXv#ZoLshogz)!v}i>i)*{Z8hGZ@uK5hxN+UyxfM3&2QzIpJi)zufa(ZKC=gr)Wde2Dp)*F^WeN0H%uB0_b|URzH^97r?p2nvg~qV`v_ZWG8DiowAb*4k0`fJMo}ndz82HyYA}|_uGr)R#?3lJ{UV+VchaPPu4|IR;*pcnPoX~{eRg)*^j9Myzc>}!<T*vAwSj9hrTO5{y*%;qrt-11r7^W9kbQ~y2T_UQKk>P`C8phv#iJs_83%X=H1LuhLFXqFOP+fzgj5xUh=lysC!h7TwcQO7AOjg`sdDS4}_Vr0x)Ptfh-GC?3#&Qo0kjhMG;IRxHfr(5RWI64ip9;B$>M)#$w8s`Zh7+VYA|LZynij+~Ubqp(U?S}Wx+k!W>JUkZdWo`<o541%z&uHI{Gq7kV927T+~v*ByT3q3ZTz7>Zd4l(27vADPPM3Fr)UE+-qhI9(I5#e$ByIPx`V!wbq7w~t8Vn7SfUnOUi8SXANC>$MbQuFL11Rx8)!l_V}UyL`!l+BEN+<fcBc-i#>Ag7SJtEeO>adO%nMDLPX5BI;iVEbpRmSq01G*85JAtdG#5Iw`ax-t%>SSP%F}=t;vnWlsvObpHkXO(EUIrnzOQC<!+d&j^fh#L2V4q;>}+$?nxiJ*Z3`=OHD0k+Bh;P6Bv9u_Tn}BHUT7-BbcQLQU)E9gcMIMe4ijm!<hHg(5Vp{tL9Wop1I%393>$QIXrUF{8?win8&>-F#=X<eyAU4fDOj}9^DE6($9nm+`t*2x1`{WPZ`p;E7=!@SS5)7@pH2{ND|B8aNbQG$135sH7Kub6K8OsuPqaByn!6FO8$=0tXNW&un5&VZ(IP$w1X%Rc4a{(k|0f!8;S`fm8SW+<rM=rX6we%;GziP;O6VFV%8r^ajiOM&oXy{jR0`s3ML(OW^G(3hJ^CYShFRz=sh%9Pad~prlP7S66JfGI);i3>7;Y#RyJW%1Ne}BMm|XOztg#;*p%C1S>K1TRJ-sSTmiJeMevxBxR0tMOS|d}oq-ol5kuQlDoiS7U1L=@ZQ1@ghW?{k!boFj{&|K`DXfDRQ0JfATbk$JYsGlBhq{@ypGMgOF>wst+kyAfZE0|V1pw_|x(}bbg->eZ$m|i`GyR6OS4h#9YGTX(yl^u$7#q?JVtME|ou<423gXlrI+4t9*5JEGrJ3PQkVz^=|5tj${<!J(g`RM^{hUh_+ZEkn;ZUptsA$93j;`u_oSOxtr!pR>$T&1vKL)8Sn`uwVZ?6Lm9ug!=x2GEZ*cnfAT-8+<(VGnmi*goIE!-1e_y85wM-cCSWu$}Rx9q%$^d9yo6&4a23(#$=2B}~gTRvj-uU|HR9S~lDnD!sZ>l{HT=(tW0E)=+(z(MEIx3;H>r^A~CHKhn=31OJ;*QecWqpoJtf6121lmU$tPyB<B!$}sEcIP$HmpddXH)QEr=iyo7j?gb$@JQf+W1ST!;WGqyrv$XDoY4aQ$6{V*$<~2e!G+P6%h$J*2#6>mH8>*Yq4i%<yeZ%`(rRD7z9`P-#rt0gA{mX=z!ih1J+g?~bsA{fHOgdu11YsX<Pi}EhJqOLdJkZ(Q2z^k`yMel)bA$HtGwfJ_D4_tih(;BJqysg(onNR9za#VtvcUk~HKr&p>;gTY@s=jUwx|Deorn8N0806b`xL7dj<$$W`UfTn#cuqfZ-O7d9$V-QbiIC2Cd*p-A6<V&S7K)<dHi)i7lYVDu05Zn0x`^wqh{_;t+GR|22ABiJxVLg+ADXryLJj}Cpq4@8z<E*FoHzR%n^t40~pwnU!t6r)+VM6w0!|xihh)!M{f&EH2zM)LXFJm&f+>lqq>&|Ugck)ZFG0K5qb|~v%~s9A5VKAmR)ZjZsG}0o;tl;6V-_Kv+Rns6YWwUWRvWvDlsD%F8B~0u^sw_lQrPyq<Y{kai2exAs^`DCf2Cs>WqrholS<0zo{EULsnPJ@7qE(gr%le;M)@U&D8BF94_`RiEqwtW~*aQb9YMr+jKA~L&HCoZwu9$(*KwILq!u=-B5MZf85-(7evWD(f=567-Hh?hLvfCe?l~3)x9hG*x*dfLN~<RH?JS=ux)k`x;%`SM}UN-)nK5#{V2vQ{)RMg5K3rZXOk<;w%fF1R(MdT(0zGog|#m$)M?0NuM9i{%y07cBK6&&9Rtg+Pgl~4ZUk-&*%p-*Zug|LWnNis80DB=d2+y)8%+1mlNl<@+8j!#XqMEi=K9BzuwDOf3Um||l!GI7(8lJzLVs~ocL9sa<0LF}>KhoNo`GR2t-*5f?TO4fuD^lu52Hl>19HnHcm""")
assert sha(sraw)=="b3071ffe386fe8fe49f2f686643c7109108a11f1507553aa9810a65aaad61010"
extra=[((0,5,21,30,34,41),19),((0,7,11,20,25,41),19),((0,5,13,20,33,54),23),
       ((0,5,24,33,38,54),31),((0,2,26,33,35,51),19),((0,4,14,34,39,52),11),
       ((0,13,27,31,38,53),29),((0,2,9,19,23,26),11),((0,7,21,34,41,51),31),
       ((0,1,12,13,22,40),17)]
qs={(0,*qraw[j:j+3]) for j in range(0,len(qraw),3)}
old=[((0,*sraw[j:j+5]),sraw[j+5]) for j in range(0,len(sraw),6)]+extra
def places(s):
    for w in {s,tuple(s[-1]-x for x in reversed(s))}:
        for h in range(1,56//s[-1]+1):
            for j in range(57-h*s[-1]): yield tuple(j+h*x for x in w)
def bm(v):return sum(1<<x for x in v)
qcl={bm(t) for s in qs for t in places(s)}
scl={bm(t) for s,p in old for t in places(s)}
def enumerate_masks(qcl,scl):
    code=r"""
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
int C[58][6],S[5][1000],K[5];vector<U>A,B;
void go(int k,U m,U v){
 while(__builtin_popcountll(v)>=13-k){
  U b=v&-v;v^=b;int x=__builtin_ctzll(b);
  if(k==12){U t=m|b;if(fwrite(&t,8,1,stdout)!=1)abort();continue;}
  U z=0;for(int j=0;j<K[2];j++)z|=A[C[x][3]+S[2][j]];
  if(__builtin_popcountll(v&~z)<12-k)continue;
  for(int j=0;j<K[4];j++)z|=B[C[x][5]+S[4][j]];
  if(__builtin_popcountll(v&~z)<12-k)continue;
  int old[5];copy(K,K+5,old);
  for(int j=4;j>0;j--)for(int h=0;h<K[j-1];h++)S[j][K[j]++]=C[x][j]+S[j-1][h];
  go(k+1,m|b,v&~z);copy(old,old+5,K);
 }}
int main(){
 for(int i=0;i<58;i++){C[i][0]=1;if(i)for(int j=1;j<=5;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 A.resize(C[57][3]);B.resize(C[57][5]);U t;
 while(cin>>t){for(U a=t;a;a&=a-1){U b=a&-a,w=t^b;int r=0,j=0;
 while(w){r+=C[__builtin_ctzll(w)][++j];w&=w-1;}(j==3?A:B)[r]|=b;}}
 K[0]=K[1]=1;go(1,1,(U(1)<<57)-2);
}
"""
    with TemporaryDirectory() as d:
        p=Path(d);(p/"e.cpp").write_text(code)
        subprocess.run([which("g++"),"-O3","-march=native",str(p/"e.cpp"),"-o",str(p/"e")],check=True)
        data="\n".join(map(str,sorted(qcl|scl))).encode()
        out=subprocess.run([str(p/"e")],input=data,stdout=subprocess.PIPE,check=True).stdout
    return sorted(x for (x,) in struct.iter_unpack("<Q",out))

pool=enumerate_masks(qcl,scl)
assert len(pool)==1730 and sha(b"".join(struct.pack("<Q",x) for x in pool))=="0aa0a466590383167c8e187b836c8d5d18944f305a70193f0ca991ae51ba230a"
print("Regenerated 1730 residual masks without external bounds",flush=True)

# Independent 2-descent: compute linear membership in the local image,
# instead of using Hilbert orthogonality or isolated-coordinate rows.
def put(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:B[k]=x;return
        x^=B[k]
def reduce_vec(B,x):
    for k in sorted(B,reverse=True):
        if x>>k&1:x^=B[k]
    return x
@lru_cache(maxsize=60000)
def pf(n):
    v=[];d=2
    while d*d<=n:
        if n%d==0:
            v.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:v.append(n)
    return tuple(v)
@lru_cache(maxsize=250000)
def loc(p,a):
    assert a
    v=0
    while a%p==0:a//=p;v^=1
    return v+2*((a%8)//2 if p==2 else int(pow(a%p,(p-1)//2,p)!=1))
def rank(s):
    models=[]
    for a in s:
        v=[a-b for b in s if b!=a];L=prod(v)
        e=sorted(-L//x for x in v)
        g=gcd(*(x-e[0] for x in e));h=1
        for p in pf(g):
            while g%(p*p)==0:g//=p*p;h*=p
        e=tuple((x-e[0])//(h*h) for x in e)
        models.append((e[-1],e))
    _,e=min(models)
    primes=sorted({2}.union(*(pf(b-a) for a,b in combinations(e,2))))
    gens=(-1,*primes);d=len(gens);R={}
    for j in range(d):put(R,sum(1<<(j+i*d) for i in range(5)))
    def membership(B,cols):
        rem=[reduce_vec(B,t) for t in cols]
        for j in range(max(rem,default=0).bit_length()):
            put(R,sum(((v>>j)&1)<<i for i,v in enumerate(rem)))
    membership({4:24,2:30^24},[int(j==0)<<i for i in range(5) for j in range(d)])
    for p in primes:
        k=3 if p==2 else 2;want=6 if p==2 else 4;B={}
        def sample(h,den=1):
            v=[h-den*x for x in e]
            if 0 in v:
                i=v.index(0);v[i]=prod(v[:i]+v[i+1:])
            a,b,c,f,g=(loc(p,x) for x in v)
            if not (a^b^c^f^g):put(B,a|(b<<k)|(c<<(2*k))|(f<<(3*k))|(g<<(4*k)))
        for x in e:sample(x)
        if p==2:
            for j in range(1,16,2): sample(j,4)
        scale=1
        while len(B)<want and scale<=8*p*p*e[-1]:
            for x in e:
                for j in (range(1,8,2) if p==2 else range(1,p)):sample(x+scale*j)
                if len(B)==want:break
            scale*=p
        assert len(B)<=want
        if len(B)==want:membership(B,[loc(p,j)<<(k*i) for i in range(5) for j in gens])
    r=5*d-len(R)-4
    assert r>=0
    return r

P=(7,11,13,17,19,23,29,31,37,41,43)
qr={p:{i*i%p for i in range(1,p)} for p in P}
def good(s,p):
    return len({x%p for x in s})==6 and all(
        len({((z-x)%p in qr[p]) for x in s if (z-x)%p})==2 for z in range(p))

# Independent multiples of D via a principal divisor, not a Jacobian
# addition chain. A-BY has pole n+2 at infinity and vanishes at P to
# order n, so the residual two zeros represent -nD.
def direction(s,p,limit=110):
    M=p*p;L=prod(-x for x in s[1:])
    f=np.array([1],dtype=np.int64)
    for x in s[1:]:f=np.convolve(f,[(-L//x)%M,1])%M
    f=list(map(int,f));y=[L*L%M];iy=pow(2*y[0],-1,M)
    for k in range(1,limit+1):
        y.append(((f[k] if k<len(f) else 0)-sum(y[i]*y[k-i] for i in range(1,k)))*iy%M)
    def mult(n):
        m=n//2;odd=n%2;dim=m-1
        low=m+1+odd
        A=np.array([[y[j-h] for h in range(dim)]+[
            -y[j-dim] if odd else int(j==low)] for j in range(low,n)],dtype=np.int64)%M
        for h in range(dim):
            piv=np.flatnonzero(A[h:,h]%p)
            if not len(piv):return
            j=h+int(piv[0])
            if j!=h:A[[h,j]]=A[[j,h]]
            A[h]=A[h]*pow(int(A[h,h]),-1,M)%M
            cols=A[:,h].copy();cols[h]=0
            A=(A-cols[:,None]*A[h])%M
        B=list(map(int,A[:,-1])) if dim else []
        if odd:B.append(1)
        if not B:return
        coeff=lambda j:sum(b*y[j-i] for i,b in enumerate(B) if i<=j)%M
        a=[coeff(j) for j in range(m+2)]
        if not odd:assert a[-1]==1
        assert all(coeff(j)==0 for j in range(len(a),n))
        aa=np.convolve(a,a);fb=np.convolve(f,np.convolve(B,B))
        norm=np.zeros(max(len(aa),len(fb)),dtype=np.int64)
        norm[:len(aa)]+=aa;norm[:len(fb)]-=fb;norm%=M
        assert not any(norm[:n]) and len(norm)==n+3
        if int(norm[-1])%p==0:return
        u,w=map(int,(norm[n:n+2]*pow(int(norm[-1]),-1,M))%M)
        if (w*w-4*u)%p==0:return
        def rem(v):
            a=b=0
            for z in reversed(v):a,b=(z-u*b)%M,(a-w*b)%M
            return a,b
        def invert(v):
            a,b=v;det=(a*(a-w*b)+u*b*b)%M
            if det%p==0:return
            iv=pow(det,-1,M);return (a-w*b)*iv%M,-b*iv%M
        def times(v,t):
            a,b=v;c,d=t
            return (a*c-u*b*d)%M,(a*d+b*c-w*b*d)%M
        bi=invert(rem(B))
        if bi is None:return
        a0,a1=times(rem(a),bi)
        v=(-a0%M,-a1%M)
        assert times(v,v)==rem(f)
        iv=invert(tuple(2*z for z in v))
        if iv is not None:return u,w,*v,*iv
    seen={}
    for i in range(3,limit+1):
        d=mult(i)
        if not d:continue
        u,w,a,b,c,h=d
        for sign in (1,-1):
            n=i*sign
            key=(u%p,w%p,sign*a%p,sign*b%p)
            if key not in seen:
                seen[key]=(n,u,w);continue
            j,u0,w0=seen[key]
            du=(u-u0)//p;dw=(w-w0)//p
            t0=du*c-u*dw*h;t1=du*h+dw*c-w*dw*h
            J=-sign*(t0-w*t1)%p
            if J:return j,n,J
print("Independent control:",rank(extra[0][0]),direction(*extra[0]),flush=True)
assert rank(extra[0][0])==1 and direction(*extra[0])[-1]==10

@lru_cache(maxsize=110000)
def norm(w):
    g=gcd(*w);v=tuple(x//g for x in w)
    return min(v,tuple(v[-1]-x for x in v[::-1]))
def subsets(m):
    v=tuple(i for i in range(57) if m>>i&1)
    return {norm(tuple(x-t[0] for x in t)) for t in combinations(v,6)}
col=[sum(1<<j for j,m in enumerate(pool) if m>>x&1) for x in range(57)]
def covers(s,alive):
    out=0
    for a,b,c,d,e,f in places(s):
        out |= alive&col[a]&col[b]&col[c]&col[d]&col[e]&col[f]
    return out

alive=(1<<len(pool))-1;tested=set();cert=[];hist=Counter()
epoch=0
while alive and monotonic()-start<225:
    epoch+=1; live=[i for i in range(len(pool)) if alive>>i&1];before=len(live)
    rng=random.Random(571600+epoch)
    freq=Counter()
    for i in rng.sample(live,min(72,before)):freq.update(subsets(pool[i]))
    for s in sorted(freq,key=lambda s:(-freq[s],s[-1],s)):
        if monotonic()-start>=225 or 2*alive.bit_count()<=before:break
        if s in tested:continue
        tested.add(s)
        kill=covers(s,alive)
        if not kill:continue
        ps=[p for p in P if good(s,p)]
        if not ps:continue
        r=rank(s);hist[r]+=1
        if r>1:continue
        for p in ps:
            D=direction(s,p) if r else (0,0,0)
            if not D:continue
            cert.append((s,p,r,*D));alive^=kill;break
    print("Round",epoch,before,"->",alive.bit_count(),"certificates",len(cert),
          "elapsed",round(monotonic()-start,1),flush=True)
    if before==alive.bit_count() and before<=72:break

data=bytes(x for s,p,r,j,n,J in cert for x in (*s[1:],p))
print("Additional certificates",len(cert),"manifest digest",sha(data),"rank tests",sorted(hist.items()),
      "surviving masks",alive.bit_count(),flush=True)
print("Six-byte replay manifest",base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
print("First two certificates",cert[:2],flush=True)
if not alive:
    final_scl=scl|{bm(t) for s,*_ in cert for t in places(s)}
    remaining=enumerate_masks(qcl,final_scl)
    assert remaining==[]
    print("DIRECT UNSAT: using only quartet and sextuple clauses; counts",
          len(qcl),len(final_scl),"no previous length results, no extra subset exclusions",flush=True)
else:
    m=pool[(alive&-alive).bit_length()-1]
    print("Explicit residual mask",tuple(i for i in range(57) if m>>i&1))
```


