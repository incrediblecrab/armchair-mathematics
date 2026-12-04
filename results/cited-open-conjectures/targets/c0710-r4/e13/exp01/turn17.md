```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
import base64, hashlib, zlib
import numpy as np
import sympy as sp

def unpack(s):
    return zlib.decompress(base64.b85decode(s))
def sha(b):
    return hashlib.sha256(b).hexdigest()

qraw=unpack("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G")
m1=unpack("""c-kdc+qSAO3|!o=1#5*0QV`jIh$xDv|NmuY;(5vH>c+N7CX>n5boE+=rdR7n>ic~CV7*tgqt;KQ=`&euU_X@0OKA9<z6ruT*YxhS2H4-PLf;R!_4nHkt=F&60{lT}mb$zG&5z`3&~$UgH(|W2trqU--jHtB9sFR#4o=pMip~#Wk#o(AhnLjsqQt$MZg?rJ>}aPPF0i_#aJwG-Uc3L@uF9XCX@8>gtx)~!Z=L?X@l5voS|#qy*8yJBt62GZOAS}O;kBbaQVZY<*NwcwtDFdN(5-O&GTlzrFT7^^gV5xDn3!hE;>isDcY6+|FYimBSslI5DF?hfWDC~t8f%>mD_-7RR@~CjJI&yQwK?EDnk5&kt%~01A1O)*^UAdVFIQSvO<0H3Owp?zh*)_ZR<4`ym%$eW8&K|GmsJ>t({*85FulLb^dnU><9uBZTSL;0r|MA{X>(mA{@Aa9z8NO+*N2aWJuctC@Z-}E80KlXGQ;vuS84b-f*IIYm~~LsMOd^Jj*qqUS$bHc>DT>>n?lYnPA9(t-QO&0VEN}8{I!GO&9&q7dJBWg<sIl|J|n`L6t^2by^v0TO^WHme091a7e?^<!Vc4yX(c@3T0gE|sT-6LBg{@;X@n=NEzifxE!IE36nR3C9p?o%?N}6*=?bZs;UCl~Fl;~j<H&y14K_WrLJX?`J}P*v*-TzqM4%YCk))>)c!--{90rO5msepjgpXT30xcacudeVtK26LFqI{ArPs>SYUU9i`%S)S^@bLW&*_6dB>`XOt;P7-m3o9s355&A^pTfx7>$5V0B!3E19EK;e)L;L^_wD%Pnj2gwrzNb;_v0cdFH2w`8H=EoV`p0-BL-Yt2IH3_0}f$dohe^<Epq3pGi-uyghgK>oA`#|J+OWZJNmyh-S`6jb5x%Z4AV=RB1dMOKmpqXs~6WIBqPv7PAC<}C-B)^M&J<X1SXCB2<x3kRGc@WPGO&f)$+M2Jv~3M-;g!Dv?5zwf!>gQWw8Fba$|EO+w`>Gp63;D?okWm#m@p)gus>2dsgnNx<?%up?tS^|MF(2rV(~0^H*i0+461;%VAvTSpl?Y41Z9%Ra7UTIpMHW+Ae<(Yh8g-oxT@_$;P+Tt?Kj@md$<`YsRnAjX2G~gjQ4prdw76_tK(&qTZ1sK}>~uNpVeugK3B5XPoS^5-;?VD<WV-M?@ehj%#4>{JaKcalE4*jdXbrx>2A;4D${zOjeC=ZpQFM(Cw%r|9D45dlmQ=U%tPAZg~+n3cg@%$EXY49v}Ft6Th$%6~mXqYgCY4kS_-NReH3+2}Vp6WCkf}$3Eg$m2SGR08<6~9K4Yn3NTxGD1_#UU4hKTS;6%H?p21JWZ3bdqG}C$mmR@!ZrcZTmLGer8O7gOYW}uAx4PwYXGAP%25D|ZIxyhB9)M~Dh#}4ic!?$Zk(+E^jT~7!PZhFoxeG+NyG!hkccoe7We(`fpFPh?13S&qJ(S(dO=R@J9anS@=8Cd=NFzv*7b7i(r}ToZM>U1z9U1wbm+m$%qY<hjDkVJjs3|tymkQCoqawD+nQDPmFH~7D0Q1JLZ@Ohoz2i^<|8dzNYo>n(w*BZ1oJYxw{37NnMfgET{vp;YPAjumG-Az;u=WmlheuKMMjg%6iEtr0QFWv&*Uj}m_Q005-(c-zPoTp2Av09BH@)`pRtCF0v6B|hw=`Woyp`$73CIb=fSu!b2XdkU=NQ@F{R8j#{E=oqKR?3e*kPJpQ16Bw0N>i-6HM#v)-NieC+mk`Z)+nj=tS`Gqbwg4#7qbD5tvck&P<E16JnMAtekGZe^i{&Bk;)^89WTQ#d)qkpmkfQ*WiT8a_R+@C5sDo{3ywow@qau@Y@<_vG)q+yN7l_=gQjw`>Gm+8Ozg%&e#ptO83>@6`3thS7wT1J%JgDdSbRO>Pb1t;WV{cj0X`96gPa&uQz4{a=?xsWp|Doo$o+qP|jedw4A}iO*?Zeo0%JSetlGi-vU3Hp3lHcRKVi>HEeVSmJC^fGwD~0FlF5muNM6xK>66w<8FKfMmpSH+!cooDDvZu6jV>DK<xik$}e$(or6(zf1H3N^s-gDK8x4D+ae7W>_`e>N1PUJu4MZg&=U3YTWN6zB$z%wW33PG4|J4InKk`4tUJ+;-~a5qptnZ9by5HcTG7MmCZB)`Auk`L*{}7hw23mMTUkx^_WCNr&K|$q)n9I~VI~f#&tDF75jSoK71oZddqUS1y6uRBm?Tc|9ygVE58KL7HzTn}?Z^8Z+9QO8`XXiJgvmkZV1omgd6#0xu)r{=ku6xr-b!MjR2G%yVGSILv>3ro=<j+c@(Mi>&>`iMLHR_oI4NygR*lg8q-v1gFl#uNeBW^L;*W5pT0&IT;+A;dF-^$7PU&HmcQ|c->Yy}|yc-R+X*#Ys(V++CkznqmIrNX=Au@sG6sQF|+&91~<Hs45yOqd(JI%x)-R-4xc|#91yygZz!H-e79_vuo-DQH#yiBCi`te1orX9YO5e~%67GyCoB+o0|W4i;VbpvJVL>;`qr-8|FuP{8>L94K=yP{KXv#ZoLshogz)!v}i>i)*{Z8hGZ@uK5hxN+UyxfM3&2QzIpJi)zufa(ZKC=gr)Wde2Dp)*F^WeN0H%uB0_b|URzH^97r?p2nvg~qV`v_ZWG8DiowAb*4k0`fJMo}ndz82HyYA}|_uGr)R#?3lJ{UV+VchaPPu4|IR;*pcnPoX~{eRg)*^j9Myzc>}!<T*vAwSj9hrTO5{y*%;qrt-11r7^W9kbQ~y2T_UQKk>P`C8phv#iJs_83%X=H1LuhLFXqFOP+fzgj5xUh=lysC!h7TwcQO7AOjg`sdDS4}_Vr0x)Ptfh-GC?3#&Qo0kjhMG;IRxHfr(5RWI64ip9;B$>M)#$w8s`Zh7+VYA|LZynij+~Ubqp(U?S}Wx+k!W>JUkZdWo`<o541%z&uHI{Gq7kV927T+~v*ByT3q3ZTz7>Zd4l(27vADPPM3Fr)UE+-qhI9(I5#e$ByIPx`V!wbq7w~t8Vn7SfUnOUi8SXANC>$MbQuFL11Rx8)!l_V}UyL`!l+BEN+<fcBc-i#>Ag7SJtEeO>adO%nMDLPX5BI;iVEbpRmSq01G*85JAtdG#5Iw`ax-t%>SSP%F}=t;vnWlsvObpHkXO(EUIrnzOQC<!+d&j^fh#L2V4q;>}+$?nxiJ*Z3`=OHD0k+Bh;P6Bv9u_Tn}BHUT7-BbcQLQU)E9gcMIMe4ijm!<hHg(5Vp{tL9Wop1I%393>$QIXrUF{8?win8&>-F#=X<eyAU4fDOj}9^DE6($9nm+`t*2x1`{WPZ`p;E7=!@SS5)7@pH2{ND|B8aNbQG$135sH7Kub6K8OsuPqaByn!6FO8$=0tXNW&un5&VZ(IP$w1X%Rc4a{(k|0f!8;S`fm8SW+<rM=rX6we%;GziP;O6VFV%8r^ajiOM&oXy{jR0`s3ML(OW^G(3hJ^CYShFRz=sh%9Pad~prlP7S66JfGI);i3>7;Y#RyJW%1Ne}BMm|XOztg#;*p%C1S>K1TRJ-sSTmiJeMevxBxR0tMOS|d}oq-ol5kuQlDoiS7U1L=@ZQ1@ghW?{k!boFj{&|K`DXfDRQ0JfATbk$JYsGlBhq{@ypGMgOF>wst+kyAfZE0|V1pw_|x(}bbg->eZ$m|i`GyR6OS4h#9YGTX(yl^u$7#q?JVtME|ou<423gXlrI+4t9*5JEGrJ3PQkVz^=|5tj${<!J(g`RM^{hUh_+ZEkn;ZUptsA$93j;`u_oSOxtr!pR>$T&1vKL)8Sn`uwVZ?6Lm9ug!=x2GEZ*cnfAT-8+<(VGnmi*goIE!-1e_y85wM-cCSWu$}Rx9q%$^d9yo6&4a23(#$=2B}~gTRvj-uU|HR9S~lDnD!sZ>l{HT=(tW0E)=+(z(MEIx3;H>r^A~CHKhn=31OJ;*QecWqpoJtf6121lmU$tPyB<B!$}sEcIP$HmpddXH)QEr=iyo7j?gb$@JQf+W1ST!;WGqyrv$XDoY4aQ$6{V*$<~2e!G+P6%h$J*2#6>mH8>*Yq4i%<yeZ%`(rRD7z9`P-#rt0gA{mX=z!ih1J+g?~bsA{fHOgdu11YsX<Pi}EhJqOLdJkZ(Q2z^k`yMel)bA$HtGwfJ_D4_tih(;BJqysg(onNR9za#VtvcUk~HKr&p>;gTY@s=jUwx|Deorn8N0806b`xL7dj<$$W`UfTn#cuqfZ-O7d9$V-QbiIC2Cd*p-A6<V&S7K)<dHi)i7lYVDu05Zn0x`^wqh{_;t+GR|22ABiJxVLg+ADXryLJj}Cpq4@8z<E*FoHzR%n^t40~pwnU!t6r)+VM6w0!|xihh)!M{f&EH2zM)LXFJm&f+>lqq>&|Ugck)ZFG0K5qb|~v%~s9A5VKAmR)ZjZsG}0o;tl;6V-_Kv+Rns6YWwUWRvWvDlsD%F8B~0u^sw_lQrPyq<Y{kai2exAs^`DCf2Cs>WqrholS<0zo{EULsnPJ@7qE(gr%le;M)@U&D8BF94_`RiEqwtW~*aQb9YMr+jKA~L&HCoZwu9$(*KwILq!u=-B5MZf85-(7evWD(f=567-Hh?hLvfCe?l~3)x9hG*x*dfLN~<RH?JS=ux)k`x;%`SM}UN-)nK5#{V2vQ{)RMg5K3rZXOk<;w%fF1R(MdT(0zGog|#m$)M?0NuM9i{%y07cBK6&&9Rtg+Pgl~4ZUk-&*%p-*Zug|LWnNis80DB=d2+y)8%+1mlNl<@+8j!#XqMEi=K9BzuwDOf3Um||l!GI7(8lJzLVs~ocL9sa<0LF}>KhoNo`GR2t-*5f?TO4fuD^lu52Hl>19HnHcm""")
m2=unpack("""c-kFQ*^;X|3@n=+V?dZ-mY5|00wKvvQd2Yc|G(_E&x^`sjMVCGiF<)4h!y+&p`5bn9-2GT{8C&YE*@3$NAmsa`<GmCeEuWm#v&!|1zDkZl;)-862Flns-~At+MGw}_|17DB(CSfOY3gdfk>NKa!*}W$wCy9w#p$LS#<|Fs-6zXf~0@otJrM>9?9xqe<;NJgV=DnKeU6yPvr;s@+3d#)+e#5-e1yYcp*<azYGh;*GG8N%%2@_rjPamng37(gg+`uh8gDyQMs}D`js4w{uyLA{!Exu^PgtENK$kfW(qiCSt=)rWkt*jg_aBiXkt8(wc#SEYTIdAYecG1z0i%~NY@U)S+)lYRoxNtl%4cKb?V4V3e^#_WD$!~eJ1x`WZVsmw6PbA2d1~2<URS3ss{42;xv%sdMOx=Gc`%{RZJF%x#DF$UA5zpxhg;&t`y3uy#h(w&&ms+g7ie%%_^{wq9kh;=%}Fx_s*AfcfDa;!ByF=#DaLdkuUr4ri19z-ZYR*8!;5wv{N?SredjT+=QapC4;`ZVrSFu#M5@#fmvU16HMD3J<9GbSlnIino$My89`2~?By=;a=6P-6b<e{=mE@ecSsI34{d#jGnzQiSGmD6DJ{qD#R`17UY3uFiNrjC;cT8bpO>d{gRtr(^9nO+c(}VrFN({>a%<o~D$J^xn=TtX(+`_uuD|RyZo6PE85_H0CpXKl=qNJtA)GkB9fL^D=FpCtjSuB!)d-jJq_@?xhmC4^Y9`D9B+2=Xn_;`Zh#~QpU|{<jO09Q9TK8|k)5r5oJik2OI;H9ImVTwDp9NUAU&Xi|3CWy9=7Z~pbW$v&s)p`a(MZcc3!FjN38>Ka14~K`&xEQR;5S74TQ(!~?F<+Q(()ogshZ0G5BJvrZ-%SnL9FJT2L&dSC8}RA%h_cyUZSSkz`*uq{akK>2kN>(mjTf-36{87Emsm;fzPu&>(w$@FS}u0TH+=puxg3lg_9KE8LDY;8z_x)pw7E-6U(_P@fW<BUJwCx7eR(MCMZr9>!tH<T{Qf2)VRVe=`h}vmsDn#Jd8xDxR=<ygaOl-?o8FvjY&@f3uJvWOxELroa?f^B#X-BTRXl!-U9cJ57{Rl?OgZQA7;~w1*TOX4>n#_6BAU_gBQsZ^Nu35=1E>PKx=0i`>-=$nCd}zF(g!8*qRxNm-9-lY{nHD<=uvtRkvx21pL(F4V?J-_0T>w%c0$5*d7!{W%rP7uD7Q|cl&E$zB2HSpM6>X7#qtT_<7c^-#}}=-wV8F-sJe}_QnRjZExkrMf(=MSdKR)x*k8mZ<pf(HAOio*Ds;IBUHN&_I#Ial$k@hkr@w#Mynr<EhG|D4Aa7}h>A)vF9IhV1JGgCRC@;U;&hgd>!*hBrn+dJHxssf(U@5VSi3XsiwQf#J6YBI<bFt(s^tK;1vWf)>*;|EX@!_pSL}Ju94`?H)!AM`nG=`I`AXa_D&gkl_yTXn_T`GA1*()f4R4ItgdAH48(>;??F3b~%2?_CYv-ro2CbbqAykxUGcY&PE!lI6Jo#w?9@Ar^1}E!bzcqK^n8|LcB)>li>hHhE;K!B|7zBA@k%5gcCG|gE9*=k""")
assert sha(m1)=="b3071ffe386fe8fe49f2f686643c7109108a11f1507553aa9810a65aaad61010"
assert sha(m2)=="9b13a2a0b4edca18abbb059eacc7498354ae38f9271e4719f70c394383af2a1b"
extra=[(5,21,30,34,41,19),(7,11,20,25,41,19),(5,13,20,33,54,23),
       (5,24,33,38,54,31),(2,26,33,35,51,19),(4,14,34,39,52,11),
       (13,27,31,38,53,29),(2,9,19,23,26,11),(7,21,34,41,51,31),
       (1,12,13,22,40,17)]
raw=m1+bytes(x for t in extra for x in t)+m2
sext=sorted(tuple(raw[j:j+6]) for j in range(0,len(raw),6))
quart=sorted(tuple(qraw[j:j+3]) for j in range(0,len(qraw),3))
assert len({s[:5] for s in sext})==len(sext)==1280 and len(set(quart))==226
print("Canonical manifest SHA256, sorted triples / sorted six-byte rows:",
      sha(bytes(x for t in quart for x in t)),sha(bytes(x for t in sext for x in t)),flush=True)

def put(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:B[k]=x;return
        x^=B[k]
def remainder(B,x):
    for k in sorted(B,reverse=True):
        if x>>k&1:x^=B[k]
    return x
@lru_cache(maxsize=60000)
def primes(n):
    return tuple(map(int,sp.factorint(n)))
@lru_cache(maxsize=250000)
def loc(p,a):
    assert a
    v=0
    while a%p==0:a//=p;v^=1
    return v+2*((a%8)//2 if p==2 else int(pow(a%p,(p-1)//2,p)!=1))

# Full local-image membership in every coordinate, for both genera.
# An incomplete finite-place basis supplies no constraints at that place.
def descent(e):
    m=len(e);g=(m-1)//2
    P=sorted({2}.union(*(primes(b-a) for a,b in combinations(e,2))))
    G=(-1,*P);d=len(G);rows={}
    for j in range(d):put(rows,sum(1<<(j+i*d) for i in range(m)))
    def membership(B,cols):
        rem=[remainder(B,x) for x in cols]
        for j in range(max(rem).bit_length()):
            put(rows,sum(((x>>j)&1)<<i for i,x in enumerate(rem)))
    B={}
    for i in range(1,m,2):put(B,3<<i)
    membership(B,[int(j==0)<<i for i in range(m) for j in range(d)])
    ranks=[len(rows)];miss=[]
    for p in P:
        k=3 if p==2 else 2
        B={};target=k*g
        def sample(h,den=1):
            t=[h-den*a for a in e]
            if 0 in t:
                i=t.index(0);t[i]=prod(t[:i]+t[i+1:])
            v=[loc(p,x) for x in t];a=0
            for z in v:a^=z
            if not a:put(B,sum(z<<(k*i) for i,z in enumerate(v)))
        for x in e:sample(x)
        if p==2:
            for a in range(1,32,2):sample(a,4)
        scale=1
        while len(B)<target and scale<=8*p*p*(e[-1]-e[0]):
            for x in e:
                for a in (range(1,8,2) if p==2 else range(1,p)):sample(x+scale*a)
                if len(B)==target:break
            scale*=p
        assert len(B)<=target
        if len(B)==target:
            membership(B,[loc(p,j)<<(k*i) for i in range(m) for j in G])
        else:miss.append(p)
        ranks.append(len(rows))
    return m*d-len(rows)-2*g,(e,tuple(P),tuple(ranks),tuple(miss))

def sextmodel(s):
    choices=[]
    for a in s:
        v=[a-b for b in s if b!=a];L=prod(v)
        e=sorted(-L//x for x in v)
        common=gcd(*(x-e[0] for x in e))
        H=prod(int(p)**(int(k)//2) for p,k in sp.factorint(common).items())
        t=tuple((x-e[0])//(H*H) for x in e)
        choices.append((t[-1],t))
    return min(choices)[1]

def sq(n):
    return n>=0 and isqrt(n)**2==n
X=sp.Symbol("X")
def torsion(e):
    xs=set(e);S=set(e)
    for _ in range(2):
        new=set()
        for x in S:
            if all(sq(x-r) for r in e):
                a,b,c=(isqrt(x-r) for r in e)
                for h in (b,-b):
                    for j in (c,-c):new.add(x+a*h+a*j+h*j)
        S=new-xs;xs|=new
    if len(xs)==3:
        A=-sum(e);B=sum(a*b for a,b in combinations(e,2));C=-prod(e)
        f=sp.Poly(3*X**4+4*A*X**3+6*B*X**2+12*C*X+4*A*C-B*B,X)
        for x in f.ground_roots():
            y2=prod(x-r for r in e)
            if not (sq(int(y2.p)) and sq(int(y2.q))):continue
            xs.add(x)
            for i,r in enumerate(e):
                xs.add(r+sp.Rational((r-e[(i+1)%3])*(r-e[(i+2)%3]),x-r))
    return xs

slopes=[];scores=Counter()
for b,c,d in quart:
    e=(-c*d,-b*d,-b*c);M=b*c*d
    assert descent(e)[0]==0
    xs=torsion(e);assert 0 in xs
    for x in xs-{0}:
        slope=sp.Rational(x,M)
        v=[1+j*slope for j in (b,c,d)]
        if not all(z>0 and sq(int(z.p)) and sq(int(z.q)) for z in v):continue
        slopes.append((b,c,d,slope))
        for h in range(1,56//d+1):
            for j in range(57-h*d):
                for anchor,sign in ((j,1),(j+h*d,-1)):
                    den=h*int(slope.q);num=sign*int(slope.p)
                    terms=[den*(den+(i-anchor)*num) for i in range(57)]
                    scores[sum(map(sq,terms))]+=1
print("Independently checked quartet descents and torsion; positive slopes",slopes,
      "full-window scores (including zero)",sorted(scores.items()),flush=True)
assert slopes==[(3,8,35,1)] and scores=={7:28,8:16}

def direction(s,p,limit):
    M=p*p;L=prod(-x for x in s[1:])
    f=np.array([1],dtype=np.int64)
    for x in s[1:]:f=np.convolve(f,[(-L//x)%M,1])%M
    f=list(map(int,f));y=[L*L%M];iy=pow(2*y[0],-1,M)
    for k in range(1,limit+1):
        y.append(((f[k] if k<len(f) else 0)-sum(y[i]*y[k-i] for i in range(1,k)))*iy%M)
    def mult(n):
        m=n//2;odd=n%2;dim=m-1;low=m+1+odd
        A=np.array([[y[j-h] for h in range(dim)]+[
            -y[j-dim] if odd else int(j==low)] for j in range(low,n)],dtype=np.int64)%M
        for h in range(dim):
            piv=np.flatnonzero(A[h:,h]%p)
            if not len(piv):return
            j=h+int(piv[0])
            if j!=h:A[[h,j]]=A[[j,h]]
            A[h]=A[h]*pow(int(A[h,h]),-1,M)%M
            col=A[:,h].copy();col[h]=0
            A=(A-col[:,None]*A[h])%M
        B=list(map(int,A[:,-1])) if dim else []
        if odd:B.append(1)
        if not B:return
        def coeff(j):return sum(b*y[j-i] for i,b in enumerate(B) if i<=j)%M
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
        def inv(v):
            a,b=v;det=(a*(a-w*b)+u*b*b)%M
            if det%p==0:return
            z=pow(det,-1,M);return (a-w*b)*z%M,-b*z%M
        def mul(v,t):
            a,b=v;c,d=t
            return (a*c-u*b*d)%M,(a*d+b*c-w*b*d)%M
        bi=inv(rem(B))
        if bi is None:return
        a0,a1=mul(rem(a),bi)
        v=(-a0%M,-a1%M)
        assert mul(v,v)==rem(f)
        iv=inv(tuple(2*z for z in v))
        if iv is not None:return u,w,*v,*iv
    seen={}
    for i in range(3,limit+1):
        D=mult(i)
        if D is None:continue
        u,w,a,b,c,h=D
        for sign in (1,-1):
            n=i*sign;v=(sign*a%M,sign*b%M)
            key=tuple(x%p for x in (u,w,*v))
            if key not in seen:
                seen[key]=(n,u,w,v);continue
            j,u0,w0,v0=seen[key]
            du=(u-u0)//p;dw=(w-w0)//p
            t0=du*c-u*dw*h;t1=du*h+dw*c-w*dw*h
            I=-sign*t1%p;J=-sign*(t0-w*t1)%p
            if J:return j,n,(u0,w0,*v0),(u,w,*v),I,J

rankhist=Counter();primehist=Counter();fail=[];logrows=[];misses=0
example=(0,1,2,29,52,53)
for i,t in enumerate(sext,1):
    s=(0,*t[:5]);p=t[5]
    assert sp.isprime(p) and len({x%p for x in s})==6
    residues={j*j%p for j in range(1,p)}
    assert all({(z-x)%p in residues for x in s if (z-x)%p}=={False,True} for z in range(p))
    r,cert=descent(sextmodel(s));rankhist[r]+=1;primehist[p]+=1
    misses+=int(bool(cert[-1]))
    if r not in (0,1):fail.append((s,p,"rank",r));continue
    D=None
    if r:
        D=direction(s,p,112) or direction(s,p,224)
        if D is None:fail.append((s,p,"direction"));continue
        logrows.append((*t,r,D[0],D[1],D[-2],D[-1]))
    if s==example or not r:
        print("Arithmetic certificate",s,"prime",p,"rank bound",r,
              "(roots, bad primes, cumulative row ranks, missed local images)",cert,
              "(m,n, mD chart, nD chart, I/p, J/p)",D,flush=True)
    if i%256==0:print("Checked",i,"of",len(sext),"failures",len(fail),flush=True)

print("Full arithmetic replay: ranks",sorted(rankhist.items()),"primes",sorted(primehist.items()),
      "curves with an incomplete local image",misses,"failures",fail,flush=True)
def clauses(shapes):
    c=set()
    for s in shapes:
        for t in {s,tuple(s[-1]-x for x in s[::-1])}:
            for h in range(1,56//s[-1]+1):
                u=sum(1<<(h*x) for x in t)
                c.update(u<<j for j in range(57-h*s[-1]))
    return c
qc=clauses([(0,*t) for t in quart]);sc=clauses([(0,*t[:5]) for t in sext])
assert (len(qc),len(sc))==(9048,34314)
print("Combined clause SHA256 (union sorted, each 8 bytes little-endian)",
      sha(b"".join(m.to_bytes(8,"little") for m in sorted(qc|sc))),flush=True)
print("Benchmark (index,root):",[(i,isqrt(1+24*i)) for i in range(57) if sq(1+24*i)],
      "largest count with a zero in-window:",1+isqrt(56),flush=True)
assert not fail
```
