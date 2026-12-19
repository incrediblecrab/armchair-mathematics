```python
import base64, json, zlib
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate, groupby
from math import comb, factorial, lcm

data = r"""c-o~|33es94ZD!)J&B^Wv&@_OUn2lWRmbE0aVHs1`!B94QCvU}`s=S+KK)qnGD>Tu_0m>pr<fJP_xQN=jhAL+;m1qI<qbErQh)yWyZm<9r<G^mH~#fmp4rQD@Y*`wG=6H^@ayo(%|FbAU(R<8zxe&ctK)t<_{ZyT11@rW(&PVE^BOj3qbzKF;2l<XTV*US6Nas7WqL2ePw8jl$^*~z!d>99XTTDCCCfUkqb1l6{@ni$v$QST4XdzOd~kYd4f?Rv!!_uS<_HwNq01($duA&GSDu3q8slgc@vI%2T(gXZ5N~|jYw0@{p(oF4^Y!L`XYYb*kTRq6waTvWY3JGtL2SFq6vbJQqs9H;hG*D<5o1;QQK`^3%`$UXwU8i&v|Q86-i}v90WR-IqK0S;rZ8>ZO0E8**<Xy-UA%{08}dN4%?x!{O40(ZG-2In`;=p>7qcn<;R^)9kR$_+ZI$`jH{&x;XW$l+>6xoy4WDq!V}tKE7U9zdB0J70j;-1>x~MoGqyYGj+4FCkfqkPeNd}yEn4fe{--<31XmT;si)ovy9=>d6+BWab_2zD6GmQ|RjVxaSo3(Wi6x=pw->QhODSBHw<b}_2hITA{@0-~)E1yUxv8lZo?nENOjc{kl{Q9)DcVlz{ZG*vlLj<6EI}6oNe!k~aYA+Tp+}GCFG}Ho0uo^OHZwA1PQ61~RBD_rI9ll$x$HVVuqsHy*$-=0tZ{Hng;Jp$FE8iRA*E{pn&y;oCJ9fzR!ZQFT*xWjc&J~wdxaI$})kg4bs8i$Wl?6aV#KURxJb3y!gQlXG33>}TGY9IpSCkD>X&(U9>hKYM69Nz#D`VpAgG~}W_o-7!KAf+|4pC(s+sv|kXf?p3p}Y=|6<LA2x7j9(jior41%Nx&Fv0PGZ@BLvU}6ay5xLQI>Lc~{+s;itiJgsbjzn^n)mfu>U#Cn3xC52}5==HMM#S~gS7V7C`W#7jECR_kX83^pATr1YXIdbru&IsX2;DwQNsjvvVGDP9Q|JbZ<<v+ul;z~ZEvg^kK~V7iG~C=;2e!Jibn)eLlx&r*n2m-KR3?LpPyW4UYWs~{Rz=04A*N#sxVNKNl(Sfv_9HIn%$tz|PN1j}O!jI7gm6=xd5p|i+RpBskv42wEp#Jwh&bcGlrcL)d9Y;y&f(5&?uvqJ$Jv5W)C6Uq9G$UI-UN;6`!qhp)i4ffh$U{Dk-`<YS{-Jf^k=7W1HN#zN8&@LQ<z1_WP)z{XI97|x7|56PFo9;P~qrA5ZX~y)lnbaWE=v51<{sw*|r*c(Da2Hx6%4G@E;ymUC2(X<2ri?6#4-!Hogub3A%autI_(VXJ9vu|A7oZcmM?Yn-Ttfno4y=FC$NxL>KH5o)XDXx5J|d8VgC{G#M4P`IJ#`8P+(g=AbsFX4byBW|p0mqTm9wJ3L{u3VuSn#S%dNDDFyx^wt<8#D&j9dN{%3_-rCpgAOuvFu0;KkkwcKUU$W_0Q7w+D-=ZRl)cawAH<&N^@xukk;r%Ym`Vxc4GRyrNjz&@vz@~PM(c2-H(-cWf@0)jQNW4?(-Em!nIWiP@<JkRCy6j1$rK-DK?FzHzsntTz+R@nym6=Md}Aw_k@PE!K!V}1Si*^zh0qRsK1{NWjPht2^cl^H3ag_EA4eaoSXK?Y9I42u?70)266KCWt3Wc4gUJMi?;DdJMOSIzfrFXe1DuE@etIw>bQ;|3#4~0?B^}38QO=v)3@o!_MWNVpf|*oR;8cmDt1*$0-ApdFcX*0q^c&thA{JN*!O>0#izaSKtgCDWAZ_fK2;CO>hRZvUb)Xi>j8R)eDeRWK9PuL{tnLI2q~x(3EUpUx(V2wT0F$NM<!5vVGjbn+=t3(3YJg!o>mxoP=&gxGD3gF6XtmK<iSNY7E%RC<lYKxW5l~d1b5pP%e<zQcK>N~JDg;yl^Xe+dGsFk@1QbvaC3?w7Hm4CJjPSnDivTWw06X-DkzNTPCkY<Fd71Xj#)t~z4A4Ojknb>r7={-RC)|XHbtK+m8g2r?>cVkYwrL^m7DL;lFzk?XPC_XBAj&pC;jt$=%9wr|NsKlz@X2Qd%EP}%8r~tGYkip}s0s99w!ua=jJc;+|KvCUVC9x3M}x*I+2{%AghKx5apA8zP3K(b>8;zy)#f~^Q<v!mJ(UlM$LYzridM|!Ut`j?U$%zr+DUFJH<?>b2c$dFIj^s-@2)SeZ`0S|`3%DiN`xo_7SYR4-oR#<Gw8|yC4<sJ3BpXFIgG1@RpinaQmb5pB}1d_O+{s8WT>)LiJLjBe2(0XJdd1zE8tedt&m$WSwUG){-xNm^s*4MEN_**ReP)WR`sp&DEdHvgo6Z!K#D+(K#&(s0$c)VggV3@;t=tOG)!qAmEr54=0&i^@Tuz)?h^R|1rrj5kAliT%|OtE(*)N*+Kam{4qsfpIDK(DU_3!RA^rk>!2fLq7EChw#M?J+AGv)c+KgIGbf4%%(Uqb@saZwe${wb6#>Pg71J4({|6>4uvO1@FrFtftr`o6*YWCJ_wApsE39BPVcg|Lwjr+FoXzJPG-;RG7z{?1dAtYl6{*YuMsYMcvq#a2@l9IdxCHYFymn1VmZA5c|@Jvl)xG*4ooFqtKN^rn82Q?`L;#gChi`<JGOk_;7Oax6-?b5a+aY^Zt;04_a?w3R`Y2hV_K^c=kCY^lQ<z<_feO@-2>@>J)64y&(gVYAY4Yr%q_a(wXi<2aaF_Sx!Lz7E4&4HI;e;1o5?@14tN!3N#N#7Mh5_(blVEMuLMgDUTxMM*M3Gd7hBSZ`oF<s=Sk%LE$Avu)9gp%XRJH7mxW@5Uz(@qROF$u*~6cbWROEEcVh>CeCXRDaAIC9Z7Cb9E_DCm+$HOu8tC$q$1IrMS*(-;^NVN8cPDQaqr3G$AUIb7aZ^Uj_zigGU1bef~;JGg3$&6!s7Z4SG4^vyvy$Ko84H8E>=&M|tO9Ie^Pls!cIp&|UUWNRAXHO{NIYrNN>A2WZ<|Dgp?7LY&?T0!Urp&^8x5ZXct4OezZ5#nkRDN%%AA@L$~jL<Yf-w3TEbPq`&p@v*(By^I{OhP}Ql+sgMk;W2Q_NPsA+vKSwsF9Q$@c=tl;|aYdw4cy{)Ey-crBWo-C={enlR{aN$drQ9m7h|KN@*&Es+6syVTGQR+E(aX(!4_cVt^%yg*YaeECsW74EVU!tHY6MNSq^<0n$T{oFU?+o)_9)=zO91h5jckP_kesgrOFuau_P26h(=Pp)+35@k)>>NQOKaTBUSLDwvWoscBN%w2;)+4`&U(cos!eDcU4JQyMGxM$MJlE0>}cD^WJ}+0bf3w@nRKdakrx$-E)>O8ZS6SemfpVF|^Oj3pkYj+~luwO49BsXp%?4^F;rsY~i6hX=1@lcCUyg{X^D9}k_}rJGAYPc1!k_0ZT;Z<qESI(%sI>~#|AL$a56&qSl1PhDU7{`uwoKQcPZ4n;dB_?G84&Laq(M3BXDFjy<}+&r}4@deK@1U9qf0Y{v5<he(jf#^I$!-Nh=bX=k&YF{SdKeYF2_RNcYak@huFcLd?6rl>#nGny0ct*stBApqL6{5g-mc%n9^5WHX(DXqR{A07in=4Mhtj39$C$&+J4Bq`7qse1&v}X6Xt>+2c>~SK;Y#kp&`9Cx-&Im!ji|gc2u&={JYF;{CG>$&}hQc9I*gr|*TK4aM0buo(zy"""
raw = zlib.decompress(base64.b85decode(data))
F = json.loads(raw)
A, B, r = 52, 31, 17
fac, k0 = factorial(r), A+1
assert len(F)==B+1 and all(len(row)==A+1 for row in F)
assert min(F[0])==0 and F[0][13]==2 and not any(F[0][:13])
print("F (JSON t-layers, ascending q) SHA256:", sha256(raw).hexdigest())

def linear(p,b):
    v = [0]*(len(p)+1)
    for i,c in enumerate(p):
        v[i] += b*c
        v[i+1] += c
    return v

def shift(p,b):
    return [sum(c*comb(i,z)*b**(i-z) for i,c in enumerate(p) if i>=z)
            for z in range(len(p))]

def ev(p,x):
    v = 0
    for c in reversed(p): v = v*x+c
    return v

def numerator(a):
    p = [1]
    for v in range(1,r+1): p = linear(p,v-a)
    return p

basis = [numerator(a) for a in range(A+1)]
G = [[sum(c*p[z] for c,p in zip(row,basis)) for z in range(r+1)] for row in F]
short = [[fac*sum(row[a]*comb(h-a+r,r) for a in range(h+1))
          for h in range(A)] for row in F]

# For each k, past(h) sums complete layers i<j, scaled by 17!.
# Split into the 52 singleton offsets h<52 and h=52+(k-53)u for 0<=u<=1.
samples = []
for k in range(k0,k0+r+1):
    full, pieces = G[0], {}
    for j in range(1,16):
        past = shift(full,k)
        full = [x+y for x,y in zip(past,G[j])]
        for h in range(A):
            pieces[j,h] = ev(past,h)+short[j][h]
        pieces[j,"long"] = [c*(k-k0)**z for z,c in enumerate(shift(full,A))]
    samples.append(pieces)

# Interpolate at k0,...,k0+17 in powers of k-k0, with common multiplier 17!.
fall = [[1]]
for i in range(r): fall.append(linear(fall[-1],-i))
def interpolate(y):
    p = [0]*(r+1)
    for i in range(r+1):
        m = y[0]*(fac//factorial(i))
        for z,c in enumerate(fall[i]): p[z] += m*c
        y = [b-a for a,b in zip(y,y[1:])]
    return p

for m in (17,24,34,51,68,102,136):
    scale = lcm(*(comb(m,z) for z in range(r+1)))
    pol = {}
    for j in range(1,16):
        for h in range(A):
            pol[j,"fixed",h] = interpolate([s[j,h]*scale for s in samples])
        for v in range(m+1):
            weights = [comb(v,z)*(scale//comb(m,z)) for z in range(min(v,r)+1)]
            pol[j,"Bernstein",v] = interpolate([
                sum(a*b for a,b in zip(weights,s[j,"long"])) for s in samples])
    if all(p[-1]>0 for p in pol.values()): break
else:
    raise ArithmeticError("degree elevation still needed")

# Positive Taylor coefficients at K certify a univariate root bound on [K,infinity).
def root_bound_ok(K):
    return all((t:=shift(p,K-k0))[0]>0 and min(t)>=0 for p in pol.values())
K = k0
while not root_bound_ok(K): K *= 2
lo,hi = k0-1,K
while hi-lo>1:
    mid = (lo+hi)//2
    if root_bound_ok(mid): hi=mid
    else: lo=mid
K = hi
den = fac**2*scale
cert = {key:shift(p,K-k0) for key,p in pol.items()}
print("Bernstein degree, cutoff K, univariate certificate count:",m,K,len(pol))
for z in (0,1,17):
    val,key = min((p[z],key) for key,p in cert.items())
    print("minimum [s^%d] at k=K+s:"%z,Fraction(val,den),"at",key)
print("negative / zero Taylor entries:",sum(c<0 for p in cert.values() for c in p),
      sum(c==0 for p in cert.values() for c in p))
print("large-k range: d<k uses F(q,0); k<=d<16k certified; midpoint below 16k:", K>34, flush=True)

# Separate direct coefficient scan: sparse specialization followed by 18 prefix sums.
# Compute beyond the expected reciprocal degree, checking the remainder as well.
sparse = [(i,a,c) for i,row in enumerate(F) for a,c in enumerate(row) if c]
def normalized(k):
    v = [0]*(A+B*k+1)
    for i,a,c in sparse: v[i*k+a]+=c
    for _ in range(r+1): v = list(accumulate(v))
    D = 34+B*k
    assert not any(v[D+1:]) and v[:D+1]==v[D::-1]
    return v[:D+1]

# Cross-check interpolation, scale and Bernstein conversion against direct division,
# including k outside the interpolation nodes and both ends of each long segment.
for k in (53,61,73,91):
    v = normalized(k)
    for j in range(1,16):
        for h in range(k):
            if h<A:
                assert ev(pol[j,"fixed",h],k-k0)==den*v[j*k+h]
            elif k==k0:
                assert ev(pol[j,"Bernstein",0],0)==den*v[j*k+h]
            else:
                x,y = h-A,k-1-h
                lhs = sum(comb(m,b)*x**b*y**(m-b)*ev(pol[j,"Bernstein",b],k-k0)
                          for b in range(m+1))
                assert lhs==den*v[j*k+h]*(x+y)**m

counts, leads, negative, holes, dips = Counter(), [], [], [], []
for k in range(1,K):
    v = normalized(k)
    H = len(v)//2 if len(v)%2 else len(v)//2-1
    counts["through midpoint"] += H+1
    counts["positive through midpoint"] += sum(x>0 for x in v[:H+1])
    counts["negative through midpoint"] += sum(x<0 for x in v[:H+1])
    support = [i for i,c in enumerate(v) if c]
    if not support:
        leads.append((k,None))
        continue
    l = support[0]
    leads.append((k,(l,v[l])))
    if len(support)!=support[-1]-l+1: holes.append(k)
    if any(v[d]>v[d+1] for d in range(H)): dips.append(k)
    negative.extend((k,d,c) for d,c in enumerate(v[:H+1]) if c<0)
print("finite scan:",dict(counts))
print("lead (degree,value) by inclusive k range:",
      [(g[0][0],g[-1][0],label) for label,group in groupby(leads,key=lambda x:x[1])
       for g in [list(group)]])
print("finite hole cases, midpoint-decrease cases, first negative:",holes,dips,negative[:1])
```
