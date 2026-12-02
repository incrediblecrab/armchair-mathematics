```python
from base64 import b85decode, b85encode
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from struct import iter_unpack, pack
from time import monotonic
from zlib import decompress, compress
from sympy import factorint, primerange

data = """c-kG8PmdeNnTOvh7O5iB5#DMwXM1MHKn+a<jB;TDANE-6^a}JqSkMDw;Ug{R;G^>msu^m)UHH&5k?)kDgN`}m15n0bk)ynyAcuUAeP$02es8_?=dJ%;oj*C*x}nUMUgS?+j=h(7hy4qDJ&}}tC4DT!ZVHj_3+Zzq+82^RJ{3~hQp|@auAj*&&&3?)l3|n<67oVyzZ7G>5K}g?Fs;aWD>`o}(~8e8<R7x8+*<r#BNMq1Yr)-!NjD<xjV$DA@do5SMZ!1om24@$6?52%{Cz7cc`YWtmLT7u--*Jt%d)neT&0e_?udP${|AYn`CepyFV}LU%u$+n6l33s2NO~KNu>XYKEEdo_Jc(CL9BidDbe(Sx+m(Lqy=vtM8*%|;)67d#>hWK%s=I@5i>B>*xDI8gQYX_Z_cP28lsq^dSgmYel${F8ClGX_|Hun6XlahpsqC<TjS!!%;jJt-<y$~jEyIJCnNE}*sti)-^I!=Vh7Gz?Va7o$l8r3QCI~lzqWmhw$BmY+}ila(tab!%6YP<m~1U8+e%B_)=J%4;#w~+Yy#)^<elsqyg6AJpKOXJ>*Rql4^}+H2b*Rx*e4mdRt7c0ZzT<qO#_W6$P8OngWDu---t7naeZ{oY@O3Qbj*tzC66k8Wx}4h(nrS};Rji`2^25~s|zYFoClk*LF1CPR!-^$yTxvu<bOxkPUSln;aajA$iZEK(F5%qh$+MOP&gSbz|=BiEJMaJl-dmE;)fj^!KfcbISjuP8Lcx&9_>Y*$U&aCr{aq}1GyF7_UJv^yfWUE*7upN#*q)%`+-+qLg0ijPS5zf(;4XnEPV;aFDb#noUfquIk#T+aBRKZWS>mu8Hcxe^fn#6=uckEd)oWpEr@yW;vR@4V-|SqH!_yOj2X|^MmLr?8ha_nB4=Y396t=wSj=iH?va)<?f4s!NnFchBW|KHnuxrZh&iDTlf9LK_6yoCMo9|SNWq*G_9TT@TMU?vF_`SxjJYs!C@ic+o}M5{eyYE+S_P}!70j%<-&&R5u_{|mUA8*eVT1iMdH+SaXXU}(kp}q-`A0b6`-fEz8G;>X4>}pBI}CI@ae6EqF@SAy1as|l-LX}EU?=rXKgp1KL+YV!s10mDCr}JkUOwiJw1XZN3VEcyA8CXjPqYVPpQs0g{HVY7TCBaAZ@s#5On=5|t|n@C6V+j%j%hI0s_vy~vsaCG=uvfLgSIZ{N`tz2(66QBCMvZurLLfZg<?Yr(3NWYlD?EGci6{LO;f2^S1Q-=vf}2M(!VMFo04DaY7$kSMm?+}eTXXm5jAiC!wKvaeYnyVg2UD;HFMO@uxHpa#xm0gd;^G!&wZ{VJE!hk&1BBpVJGYc)^qwnT7IKOf5W)ZtA%DTD`>#}ma#2~yQDs<OO0X4_(-pyS*mT(^^&&W<x-oBucsW?(^41m2VFr6M*pA@(xYY+q{nZ+P~*Q)nV<>@yMgr=>WUTPTIsjas1$!xIs8#4+TvTQ^Ixh{$Y0|BlD1zGe?$C@Ci9hg{fgK(*f(l33Ub8WY$>;;+?IaAajO$~t=_*@tFP5WG`%MNYwCZm4J7kDd62O|`tNl!$?V~*hbFULS<@poq_?DBWzAskvbuZHvyL_D)Hj{V4Z1~Nb?o0A`*)`szhjPftkF&@-Kh=O&_(>Soo0~d_&ex#tTE|3xF>z2oZWLi_S*S9?EstCtoN)7YTvNO-mo9uFt2a4l3QKE20G}$*jvuWEpvIx+T5xg9XKBcm9qnR|E(4_wkJ-n2iQ1l-xI5+&uG&#Hgw$+6Sa55yi@1ySW|4M<es?q#Jwl(J^p+40&3q<_APthEqee>Z`FY`uqG`(st2*)exwgaH6sosbRK(x4GFqPdJY`g3}%gjTw~jJ%mKuADsyPC?R#}#{Cic933kE;X<$v-{#6qg|5x(Sgf_6omcOY3vEU*7jrBRPJ}34S>OQhZKQewae^hIJCjQUtqo0}QpV^P3-2>x&;FJ77d;g;mynbTLzo_Uh`2LrxNrJtU(9I;wdD6M(*h_rBmk@gNj;GgOB(&Cqp);X@7Tg316KpUcl_toA31)`xkp=1Jk9ju8GaDuutHb^?+S?F8?%<xZ83gx;9|V~Uf|<Br3Kt^Cg$usJ-a}9NjyyXI#tkV81+>Eub;M_O6nq|q2-1Un5+pqdh4;bid>DGAZLYXN!<=i+Ex4kdbA|0S3>m7iAvgyy1et|UNg0-4b4i;e`BgB!A}$orl9nlPz)eH2kvWQ?12>4ojl{!-kh$H!>|)5!$`$Qh1qTT-ED73z^Ro~i$=LEa<rd6);!_0$m=*m5zoH*2=AsQUgaTGAV_B284koTyt4tp<tB_eEv_ipl_;=_Y?NN|BxF>Bp+U$sdYR9~GtkI5f@A!i6LIMd;lFmE&iQT~t`W^N6)Ca$(4y^W+K|9#vmp9BAI7n|olv~n}Z^K-A>i5J(eNTN<?wE%=%7A;c@2PW-|1Can;30whNc|)8dSqUYv~i>jSYgXM>b|26q<4(zL_bf&I+2gcN80*Gxre~J3LDZx_%=#;WFyE+Q@Y-k?r6(&vgLwX>=<2XX0FV@v$V|MdsnWkmT9TfL2W46{yYUknf{-$bb3|VLn>{bXfu^*ov|}EXh&Ii{LuSjNuNvlSz0}jcOvgpN<})82I=uh@k|PRCJTMmT}ky*l4{gSwFCRLRQZ)u%e_>EHPs@!iZfMtJFFBqN0l_gY9XU)37nydGgN8iD|6+m3|xdz@VIzdMd%Dy?sKiKq@-S1b#R1iO6r!CbY<mDMU0B}p{Xh!{1xM_*vr*8rb=EV>Nor$G}V~HWaI^Hzo>j%SDr^q1Rpo}Zz>(-s?toKa+PPW$izn**kZrRmD@p28QoRv!%9YnN~!~W=&SsQ@97IPeZ`v7_Nj8|RLK@wK2;MhQ{K4Kd?nLmmZ|S#$_H#Z;ean8@|fcFIpx7O^~RBQQ=d_g4qHak2&}<0CdfLqQsOJ8;w#c|>UMJGtT~g$oT+uFJEM&=*6)l*$XO-%%;kJ0`;5>1%WA?){;AaKmDH;S)}*h|4Szo!?4`CpNS!`P&AnUOy{W$yTd%yWw_td+CusToiwEqJtuxp>s2k(>gL1VUqS4i<gT14itK|n*o5oXaTuWEf+=;c!L(S6h=NN15v^s%2jkRB+*Rj@9thv8x?yow56lg{du%4rH`j&_bIo0g{dMizxTtnH0SWO)vfgGBe`>U3GQzx^<x5c-uJDcks%m`*MhbGtTgSwMl-GfW}ntP@;_JG~j+!ye+=ANjzBWm~fAO;zs32lz#zbEfK?aTSx%ek4zIX|N3yrj<a4%?b@=k0lXB-?W*18j%w&RP3&WBs}8AQ$KSNu7(IVb9KutjWvN&*Y=B!~e+sT<r0DW#wWO`Et(WqE2#=8o6L^T%=?#__e<9$%9_-FuV{c{<U**xdTqmW!lK4Y|Q1A*vk%#vzHm@-=&HEQgTUN!VfWBMrkg^HJ9}1QsN_<OOYGO%V$ySXOiP*{|6E#)v5"""
codes = [v for v, in iter_unpack("<I",decompress(b85decode(data)))]
assert len(set(codes))==1163
def radii(c):
    return tuple(2*j+2-(c>>28) for j in range(28) if c>>j&1)

# A five-pair mask supplies a second sextet of simultaneous squares:
# X=(2a/q+i+j)^2 and X-(j-i)^2=4(a+iq)(a+jq)/q².
# Thus on *each* of the six monic quintics obtained by dropping a factor
# from X*prod(X-d²), all five remaining linear factors must be squares
# individually. Reuse quintics that occur for several different masks.
def model(s):
    r=s[0]
    h=prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in s))).items())
    return tuple((x-r)//(h*h) for x in s)

def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return
        v^=B[k]

@lru_cache(maxsize=180000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    n=0
    while v%p==0:
        n^=1
        v//=p
    if p==2: return n|((((v-1)//2)&1)<<1)|((((v*v-1)//8)&1)<<2)
    return n|(int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1)^(u*(b>>2))^(v*(a>>2))
    return (u*v*((p-1)//2)^u*(b>>1)^v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

def rank(e):
    dif=[v-u for u,v in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    detail=[]
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        goal=2*L
        B={}
        def take(b):
            assert b[0]^b[1]^b[2]^b[3]^b[4]==0
            insert(B,sum(v<<(j*L) for j,v in enumerate(b[:4])))
        for r in e:
            a=[r-z for z in e]
            a[a.index(0)]=prod(t for t in a if t)
            take(tuple(loc(t,p) for t in a))
        if p and len(B)<goal:
            levels=set(range(-3,4))
            for d in dif:
                k=0
                while d%p==0:
                    d//=p
                    k+=1
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(B)==goal: break
                den,step=p**max(-k,0),p**max(k,0)
                c=loc(den,p)
                for r in e:
                    if len(B)==goal: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(r-z)+u*step for z in e]
                        if 0 in a: continue
                        b=[loc(t,p)^c for t in a]
                        if not (b[0]^b[1]^b[2]^b[3]^b[4]): take(b)
                        if len(B)==goal: break
        assert len(B)<=goal
        table=[sum(hil(loc(g,p),s,p)<<i for i,g in enumerate(G)) for s in range(1<<L)]
        old=len(rows)
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(4)]
            f=b[0]^b[1]^b[2]^b[3]
            insert(rows,sum(table[t^f]<<(j*len(G)) for j,t in enumerate(b)))
        detail.append((p,len(B),len(rows)-old))
    ans=4*len(G)-len(rows)-4
    assert ans>=0
    return ans,detail

def chab0(e):
    # At a good odd prime, the Jacobian's reduction kernel over Q_p
    # is torsion-free. At rank zero a disk containing a rational point
    # contains no other one. Cover the trivial Kummer fiber only, which
    # is necessary for the five square factors and includes infinity.
    for p in primerange(7,180):
        roots={r%p for r in e}
        if len(roots)!=5: continue
        sq={i*i%p for i in range(p)}
        allowed={u for u in range(p) if all((u-r)%p in sq for r in roots)}
        if allowed<=roots:
            return p,tuple(sorted(allowed))
    return None

inc=defaultdict(set)
for c in codes:
    d=radii(c)
    assert len(d)==5
    a=(0,)+tuple(x*x for x in d)
    for s in combinations(a,5):
        inc[model(s)].add(c)
left=set(codes)
hist=Counter()
proofs=[]
stop=monotonic()+240
for e in sorted(inc,key=lambda t:(-len(inc[t]),t[-1],t)):
    affected=left&inc[e]
    if not affected: continue
    ub,detail=rank(e)
    hist[ub]+=1
    if ub==0 and (cert:=chab0(e)) is not None:
        proofs.append((e,cert,len(affected)))
        if len(proofs)<=4:
            print("rank-zero certificate: roots",e,"(place,image dim,new rows)",detail,
                  "(good p, finite allowed branch disks)",cert,"example radii",radii(min(affected)),
                  flush=True)
        left-=affected
    if monotonic()>stop: break
print("distinct projected genus-two targets",len(inc),"rank bounds actually tested",sorted(hist.items()))
print("certified rank-zero targets",len(proofs),"ten-hit bases excluded",1163-len(left),
      "surviving even/odd",Counter(c>>28 for c in left))
print("first remaining radii",list(map(radii,sorted(left)[:8])))
print("REMAINDER",b85encode(compress(b"".join(pack("<I",c) for c in sorted(left)),9)).decode())
```
