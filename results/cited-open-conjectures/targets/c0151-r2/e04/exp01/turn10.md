```python
# Independent verifier for the turn-9 certificate. Standard library only:
# no graph atlas, floating point, optimizer, or graph-isomorphism package.
import base64, hashlib, itertools, json, math, zlib
from collections import Counter
from fractions import Fraction

packed = """c-oDb32r304n!}c0<<q@G5Y@3_%DLWa=UtZ{s4AXY9lF%OHldMYWn)BDJLE??No9qHI<$!e={-MdTKlMoO(}vrorF-mA=aAExlS@X`Py0b+?jgZfTCL#Vfs*mi4k3T$SfuyF#Z8==H+H4S|}c#^#tUm2+ZcnNVy)Wak-b4+dvRjRCrPdi63`R`y~T&aa-wN&U12hkQ~<_ZG^sSXhf^sVvFE-x6A^5G91Qh&9*4vmcaF#?)pd-+gU+qB7P`xQ;Q(^ZuG;BF8v6y8Sk1Jv+_3q!n%OzK)eU#Ku`w+b#8s_B0Ed;1pV$?-4i7oFZ$r^er{@GAG*Gvo)z7J+Y+rEVZt@cN#F0fO(yTgd>ldt@Y5ev>Ph5B16$=&>FoOx1NLb!!J0zsRsLCcv)Oog8iB;uQbj^6SYpb#e474d+Xxt?sz|q14y+DtZFn44<!^?&Y18^Wwyh*epW}Zozr;ty;zEhOU8U;Kcm#@)oqVU_R@;g=5fi^B8|@3A1Zo1oX31qc%4&`^5Gd=JmuFfc~ikh67r|QDPi0Lop5qV_K&He)`mtjb?QvYjK^3o(!oK^|IMe+_15A=rowy4&?&jfTDRP$HnvpCnlR&Wuvs|UZcer#@w&qy*^bx$SgKWCA4@$yrndJ|liIT@L|_XdK1Sc~AM_?`C`0C5XU^qmtTo#0DLNv|qGH+iSuhlN-;z=1DOT~W?&v5p>sU+a3OZ7H-{|z!(0!IU?j@&DfWk;)w&%rA^u`hk9_vcpoH-&@EoZ0g-8h`>yK6N0X5C%tpUtLGwUu!SwDVf`y<|B@S?#=6Y2sZfrFw>!$W*$buZ%Y>G)8=_ykee7uA?Ivo1wW;AQ8G%mNbRDrVyu~)YF!0?v|7OUv9-fhvci%ZrZ70%g_-)XX-$CsPPQo_N-tsP3U8;(h^yKjkv2SoHDHVqW<YwjL`4Eg6sCMX3SlWSFJi}(Sk^A_PHb5IgY*xt(tc^Y0x?y&kPd@ULJeJpx9Unu@_lWZ9k;EB27i5If(u3gud;Xhwz>jvlyw8fa$Fg#BtWa`&c#^G=I?iLbWZCAgp}_IP_L+{<A7dOPw|TOABlL>>-aVi8N)!@jQyL7}(H5N7Zni(G?$t(iE0j$xMIt5Vyi_o1b0wkE(;#Z)6l_bhO`Oe)PP_h(HiCnT^+XY0~+qDgOJp2>to*{Tx<a7}}a}h$s10(QhJ{a6##cwDBV^J6@GbKTageXLf%PuCSXvz#;^nbswb<*~^s2;f5M5?Z{EyE6HSMDOzgS#+@Yvv5dhbr=HD>&O_)=3bFE`^n-#In~W&bLbwdWw!F{W@85IKZ*-98Q49(1KE>tV)$`xC|Npo5@8bVWx>ozn0xY}s?;qkO`vTldAsiwbhCqUKJ6_wuf5PJ$UZX@vpe1Kk0x>Bb!oo7Rn(U-19b&Zv-i4bi-Z$FZy+L7T*@^Ramt!?~?C<ZjNTyS_LJ-RUFKo9c3M$}#zZFH;SDy;AN$VSeJiic7zD6s{;B=noE?v^T-w0}10C^1H94C|!QW?9h6WFv*MXKH+!)BqLOtwiUV-JLa=_4fdva8WZ5?)=DponOqQ4fB4h-?Aug5VY)B}&1sgGlypurEs)eJVb!aTLQzH>-*>2~-BTPVPd}?V#i-K=C2@UnKpM?L+cECH=c(pR#;N`Yjo2K;YoB9cNp8#xu(!jMlU4CLe>QA59DvBb?pE0`xT>;NjF*qK*LNAJrL{@cgsM?#VrSZ>5TCQ{c>%Me`|!V+Z4IpG`J;l!*rVNYaVa(N>OB1-ALw0*Wl>U?nt=d%?{>bvpV9m}^G3XLlKUcciA1&0y@O-TWD&c<)dQ?^0MJg6uyi{u6=U=U3s3FlXcsUtQ@-{wEhzz*ANfaK%L-jEyH%MFKhiI{Ar;L9n9W9>2?m--S(xUc{V5NEO&5(HQcz8LqsJkgVJm(Bed*$fmGQrA6(4Nyyk_Ms~cll&WywVk|q0D=~8Ka-t$ck)w@SDNDApF6MEJl?N4vFhh-90JwDwQ(>nq%+R(#a+b#H>MolI6H3sC)D;4cg2D#33FYC0S(!91L9UGrYbH_D1yrWy(H?<sO;H4SGX;inq(lAQ_!oQ20FQoV6=Z|kk%td?_^=L!>dLm4LK^k!Pz9ivi;9qV$Sc@$Gic5Dm~j&BtX+T<-Bx*HFc=vYgHa(oh$cc~8<c>aR};j>4dn}}N6{b_f$}h;Jy5#bUB0C%89T!Igq!M7IoBtru2j3`)cLL@`zPNCs!&$hp2<BZ0BLIR*{O7HczV6*p$L(wO2rm%m!!gq;vK8Q;*=ottAY%7TS^eTV;3r(I4|S%-tUv5Y3v{G_X$6M^u*Qm-zDz*C0dGaGA3ZZZ44#&3@8=5z-xBdo_8ScDr0E9PGc2<;<SzV+%P@o(%z4+NhZe^{_b+PVazg9w?=l{tJzR2$cmnPe6+1Ry_bOeF2fZL)wf7v#RPKrZy&S{io^Hxp^Bzu)vT*4wzbpXKUJkFZpmsI-g#`DO{(vhkj@V^XB}~oBVS<%vZ}ezgKU++k-M&mx^6f~N>wLT)lFvKLUP0NEda5`*mCMFL*PnLNpVhd<sK`1w(ms=>Lr+Km*>pBT<>9tFgk<@P0y<3knSjyE%_3G&HrZd+uLn(Tv_)aC`xvL{Wusyhcr)d;E)4AXA^jx5b*T<P|v=G%0jfNT~&ZJVMI<AQAbwtQ1Q{w`Q%V^J%Zv@zpP?tqXrpoZdD{0ZNBDSF<jyv$5VyLuyr63Y9e@Z<k03_B`RqTd*2Ej*t;sft$;0<?K!Ve^rY!6O*vZ+LAKGodOW&{Qis;CaTkwU#pKor>d=HPaucMiXFMyHV{Gua)MFU*sBjYN002o*X%FG9=#y4vie)AE%3{<hG%OQs7a1o{xuX2eT{OMZ%lopf1|7l1VpvLw8O#?0Eb?#d*m-TMqM-y?m$_eGp2U$7rO9s&tg$=#VBz~bb-!QYc~*Wjcl(2qLcVWawAG`Sab&7-R6*DhS@Tjw9EJ}nq<G|b%X8U!Qz3K6AA2!Zl?UUh5WsvcYo9{s*aAJ%ETVRBO%Oz`I+>)V%P{ytme;1bx-06E<9QdfQ7~L`7TzJB$i2$>l)=Rp9l8;^KQQxsB7tZ|Cz)dD$b3Q8pAmQ6;b(;P4lmi5B!1-P7}{Ayo;-Ss%b@C$Q&u5x?X5eLeuN87-tu4qt#NBnjyk^7)F^TI_>f57NAoZvxfnLJtE)Z2q%L7DzhLxD?NWKDUTSYaEWwrM5#(WX89WRxqe-|80|L_N)Rp8adBK(2FzAo5+j*xvV`EkqDg*4K829{kp>bUiZ<YHb|H;vTzm94h;Ha=M2`lTD98{ZWWh0+8j}R)M*OGCd)qW4^RP6|mz$I4&#V;X3*(niT;pR;O{NsXcVRXLX8@_7<cLC^D9wRP#jvzhT5jF*w;@-r=Ar$`>s$}q;Nnet4R$u6o-CIOE%us1zM_9{Qr7Ae1A7RS7nfJ0Q2|0b_XIlbqU^T%=@~gs+F7Vr<y{ooIiJ`r#okuH=macZ5-CXrNn|frvvOc0;nXgK(E<;z3mafjOuAa@kg}2mq4_Ejh$gcu#byqC@!H7f+7p?jjk+YDwZ2i=y^R`qPVPQ8`3}OZ8j3~X53{<s&5QJ{9g{bw5*U#*GS^gDOhSnamuJWzN<!U*)S$lzLe1q_#NwTcAaCErzX}~wnz7Qnzw0TRP@5a={9uQXHza4*uQMw>P{A`up6y5N_dw<vmIGCVk5G))pe>Mtk1@_vQpuSX4g%~Jtc*gnQWo@P^$D<s)b6D&HV9+%NNFE&19FoCs!b&Q8$O$SPFpr&ysQH@`A<-d}<F}6kJSkhctfXr%!i9j$xY!|48U#|W3HY7S@VF0A|5>z8VSbAGA=*EQ^2z)|v=D{hNM-NuMLlZ4?I1~AUi`73>!$FdNz_s}>}07h2z|oKx`Wb}j-vwOqe(@8MGCg7WW*C<;}ntxZ69sG?bL@iAcW0htmbSG(Q>LRQq2!)#{rr@W8F^Oiur?LQR4nd;KzbHfv|fonbGi<z7ql^DHr)ysikkJz`GgWd1ezy7r@k5^Op+mWrWF(zxosft-g<OE!bFBR`5=D<mvN-R}ATkj_K(c^kVj%b=N$zW9;4OIWZIzE;$u>`iQjzELIey)u8#MAzcQzFJ{C@S83r-hWdzzo^%@yit(4O?V{eZZ=Ys}kw%6;dcNYPVI0GS_Gk|u_4(?+OJfL!pTaKphay#2DTIs}m#s#0f0L!<c*g$j&h9qv(ks88SCqSrAbQz7-0wy&tJpz2L!jVynZs3I7hnF(w|VV{nphvj@lD|@6=_W$OQjuscWeS-z8lunseGtchbjGhG&L<hjc3M>=E(j+D}TAqm%6N_+tSY>rWyv6tq;Msx9F4TbfD39mS@skd3*1qKN)?{jOH&X;Y***{lx|M7vuzBc3o5b`X8X{eDV"""
payload = zlib.decompress(base64.b85decode(packed))
den, blocks, density = json.loads(payload)
assert den == 32 and density == [[1,151],[3,10],[15,1453]]
print("portable JSON SHA256", hashlib.sha256(payload).hexdigest())

def psd_rank(H):
    T = [row[:] for row in H]
    rank = 0
    while T:
        pivot = T[0][0]
        if pivot == 0:
            assert not any(T[0])
            T = [row[1:] for row in T[1:]]
        else:
            assert pivot > 0
            rank += 1
            L = range(1,len(T))
            T = [[pivot*T[i][j]-T[i][0]*T[0][j] for j in L] for i in L]
            g = math.gcd(*(v for row in T for v in row)) or 1
            T = [[v//g for v in row] for row in T]
    return rank

edges = list(itertools.combinations(range(6),2))
def projection(order):
    return [edges.index(tuple(sorted(pair))) for pair in itertools.combinations(order,2)]
def extract(m, positions):
    return sum(((m >> b) & 1) << i for i,b in enumerate(positions))
def subset_mask(vertices):
    return sum(1 << p for p in projection(vertices))

root_maps, block_maps, ranks = {}, {}, []
for k, typ, ids, upper in blocks:
    d = len(ids)
    assert len(set(ids)) == d and len(upper) == d*(d+1)//2
    H = [[0]*d for _ in range(d)]
    for (i,j),v in zip(itertools.combinations_with_replacement(range(d),2),upper):
        H[i][j] = H[j][i] = v
    ranks.append((k,typ,d,psd_rank(H)))
    assert (k,typ) not in block_maps
    block_maps[k,typ] = {(x,y):H[i][j] for i,x in enumerate(ids) for j,y in enumerate(ids)}
    ext = (6-k)//2
    roots = tuple(range(k))
    root_maps[k] = (projection(roots), *(
        [projection(roots+p) for p in itertools.permutations(free)]
        for free in (range(k,k+ext),range(k+ext,k+2*ext))))
print("PSD blocks (root size, type, dimension, exact rank)",ranks)

four_projs = [projection(p) for p in itertools.permutations(range(4))]
all_projs = [projection(p) for p in itertools.permutations(range(6))]
cliques = [subset_mask(s) for s in itertools.combinations(range(6),4)]
triples = [subset_mask(s) for s in itertools.combinations(range(6),3)]
density = dict(density)
u, z = (0,1,-1,0), (5,4,4,-8)
B = [[48*a*b+c*d for b,d in zip(u,z)] for a,c in zip(u,z)]

def rhs(m):
    def a(i,j):
        return (m >> edges.index((i,j))) & 1
    def factor(i,j):
        x,y = (2*a(i,t)+a(j,t) for t in (4,5))
        return 96*a(4,5)+B[x][y]
    return a(0,1)*a(2,3)*(4096-factor(0,1)*factor(2,3))

def residual(m):
    value = den*rhs(m)
    for k,(root,f,g) in root_maps.items():
        H = block_maps.get((k,extract(m,root)))
        if H is not None:
            v = min(extract(m,p) for p in f)
            w = min(extract(m,p) for p in g)
            value -= H.get((v,w),0)
    four = min(extract(m,p) for p in four_projs)
    return value-density.get(four,0)*(9*((m >> edges.index((4,5))) & 1)-4)

seen, rows = set(), []
for m in range(1<<15):
    if m in seen or any(m & c == c for c in cliques):
        continue
    orbit = {extract(m,p) for p in all_projs}
    assert not seen.intersection(orbit) and 720 % len(orbit) == 0
    seen.update(orbit)
    slack = sum(residual(h) for h in orbit)*(720//len(orbit))
    has_one_edge_triple = any((m & s).bit_count()==1 for s in triples)
    assert (slack > 0) if has_one_edge_triple else (slack == 0)
    rows.append((m,len(orbit),slack))
assert len(rows)==120
pos = [s for _,_,s in rows if s]
assert (len(pos),min(pos),max(pos)) == (113,612,35070944)
print("exhaustive labeled masks:",1<<15,"K4-free:",len(seen),"orbits:",len(rows),
      "zero residual:",len(rows)-len(pos),"positive range:",(min(pos),max(pos)))
print("guaranteed coefficient of Pr(six draws contain a one-edge triple) in",
      "delta^2 * (4/9-||A+Y||^2/n^2):",Fraction(min(pos),720*den*96**2))

# Check the normalization and collisions directly on a weighted paw.
# Loop over all 4^6 maps, allowing repeats, independently of the flag proof.
w=(3,2,1,1)
E={(0,1),(0,2),(1,2),(0,3)}
def adj(i,j):
    return int(tuple(sorted((i,j))) in E)
n,m=sum(w),sum(w[i]*w[j] for i,j in E)
total=0
for f in itertools.product(range(4),repeat=6):
    mask=sum(adj(f[i],f[j])<<l for l,(i,j) in enumerate(edges))
    total+=math.prod(w[i] for i in f)*rhs(mask)
sq=0
for i,j in itertools.product(range(4),repeat=2):
    entry=96*m*adj(i,j)+sum(w[a]*w[b]*B[2*adj(i,a)+adj(i,b)][2*adj(j,a)+adj(j,b)] for a,b in E)
    sq+=w[i]*w[j]*entry**2
assert total == 4*(4096*(n*m)**2-sq)
print("weighted paw n,m:",n,m,"exact ||A+Y||^2:",Fraction(sq,(96*m)**2),
      "six-draw contraction:",total,"target:",Fraction(4*n*n,9))
```
