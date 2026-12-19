```python
from itertools import product, combinations, permutations
from collections import Counter, deque
from functools import lru_cache
from fractions import Fraction
import base64, hashlib, struct, zlib
import numpy as np

# Replay the published tree, not the generator. The numerical checker below
# uses tensor Bernstein interpolation and extremal shape corners, not the
# angular-speed estimate or the sign masks used to construct the tree.
encoded = r"""c-qZc&2A&d5w777nI%kkp*RqBJ&_I~AY`8)IV@tCpbjgD5U9fn;5~=I3~Ui01m++ZI{OkNh+iO2u~(n>5PK6RaT2d1Icweg0x_7bzwYXup}Y=q2n)sP|LNbV>Tl*D0Q~x=00;0v?|%Ms_&waue+=)#Uj8HaD0?3s!N1`HICSB+^T+TzmwV*+V<_M^*)OuUpn>0JPvE`me*TuL^|Ri)uAR5@pFrQqAG*8`dXK5icd7j+@UaVnOL-sOb)~UZ<Kz!q$@j7ydM>u}QI=7e_5a!L_S@GlTi((8Aux644ggEAOn;3_t02T~zpbKD6$HkAq#9IySD*KwggpqoFQp|rmhgnQy_%kbb2M}^cd;<OTt<YU8uF-~jbR(us>)CgfAgs13gXiB#_{2*;k-4ie61g+K81L`Lp?1Sp0$LyUw8ksp6;Utl&bHs*T=H9V@UUu<^>u5Du_vExOV%9`=<Mb`)S8pzg7<$S5D`wF>_>h?cKjh=0bP2#;gCSHdt+JZ3>%De@tmgh<DfcLxKOF6rBDn&w=X%zUztW^`}J~pTVZ*t=Ff3ta-Nl3{>hqe^Fo_|IdK`pAyGo3+<z38o|iqk4O`R*vPHgK*m>ksr6JMVJgd!8P7p)1mSrHy@Q?|-v}OMNOt^xEGqa@f%Qg!rAM#>Tx$oE@F^udyYz(hG@n}=MiS3ekjR-xOv!~gjOB8f-yzINK9zZ#)12b`?zob3$Io)i+jES07_;?M&W#)r551fdJry~ZzLg>~K*BL*LYx=!W6q64UeKJButR;#$Tl#Q#JFNSZ#gmk?@66K3hQ&#-aX4ts7D!`xG-9{%&q>w<!omIvNLLFFgM=+GdT78<J8S#Ls|>x_cWSk)E6peLQjQK{b$?Pn5}Q~7r<$03zoxvt)uoUZ-Hw!FSVaRO)F`ZYadr>$CZxn#7Q32o|j$Y3;Sm&^-iRnF<=_Dqq3`h1*J${4?U%PqEiYxtdw$Nsi#s`l{Gxq8YlI`PUU`-e#e!vpG%*H`{c7ieXf#r(HJV?v_BQuIc~r1I1TaWYtVAJ$auH3*Ef#WwD&97@tNocn{VT_iK{<j;}b_=5Ak`^ayv<R^uLxc^zq!)9m3SdClvp)w<kkW*2Z&)Dd;#IOD6MR^+xSEcV|1N|AFh>Aj;!W=@@ePk4eXAiOa2`@`DXFTWjQ?p6AMYGPTnSxs0=xvk_$NWtim}Qk~4HOR#cD^kKH7Q^oBsrMz9w)g9}-0;UkJJL#_aR)6N+?+o^`%eTP!$s><CrW_t-)`!q`G#>Y-@o5codrIvmG+=f84xH0G?7^k`zl`?#ikN4H^FltRp3|7Q9`^IPw}N*vuJcZY9w5_<+FrR8W3LcPui$YHDfFxIT3MO*P}t3^&(yD0UzW#?c@5}z&xy~S#>N<W1sppkTduwW&%-%s_75}c-Fkfve<`qRxDh>#_9M1oZH4Xsxtm+Hm8UY#*w;q<bq;esm94FbZDd<l@YzuxX-TYhe<{Q>rLytqwcLWN-?Q}o4*NDspU!7g%ZK=q$~185nQQSg8X7~aqlVsl+jjH2opCx^`o}%w0Vp-FfQ4CUe0Cq2gl@lmo^yU5_|_Q+OY@WdT5M;hH0wMvmbjjM=(=_C@AKmGB8-g*$HwI=S;d&R=7XNL*VeyWt`^o)8J||GXJ$~Fv#z~~?O2uE8+1-W|DNZ1KS}RD+S5~iPmb?Z;a<~qFX8bX^n%`DIyLv~Agk7FvHYgT_wh>Vh4xZA&-V-ae6D9_Pxt3i?C;olCMc)kf6ZNcyhAI9%P*x|TrbEeSY3*zZtT1a<{^3AS#(?Ba@w9sd)rZ83;TxrS)rcQn6QOS#IwTT&E+QEA7ZW`y@6P~>Umy6p7>u{ucFynf_fc8kz?|cp63&hdRkS+`igy|3K*{nIGH6LPZf=DLS-igSKDNVheq4g&}HvJUSq=XtwVLvdcAO(XyG);f~ZMqHy!$DA$eOQ7p?r5QyO&Yqw8K9@%dX3^bMBaGF|#;%l#k1F?8i?%Y3_^w8ocOr{Gyskw2#Gp>|~ZqBbDdil85A&$Zk2cus3t<0<GFti10W>npVjyfUMfKGXRg`SnWm)kx}DeO4MA1#|DW^jSkseB^A_H@!!h&Y8|<B~PnB=P~#tSjyriu|8XDxW}~bJr$_;5Z@Qe<dzh-*R;;pL~d%`_j2{MLOg@mk7U1&^^^K_7j#NdVvKz!yzzXPp<jn}F2G``6Dof!XZu2=($vRPyCEM-Y`sQ5k^dj}7LoUWjCqd;%XlP+hTR3v^XHU`x(cOQ%3v|q>%SK%mK_+!hBO6cTM}czmQ=~z|HRuM%c=IB8e7$6gA|wjM}edJqG*y65HJMZ^A*JYKhMeL@deDFjU8w|SRb#P)#g=N8M5oh#Q5$+SZ@(Qf3xMV_oxZj^ZGoWW{iuY>>G~{C8oVBrrD<P@ZBV|XYEoqjvMFeO7U()3y$OYvapiZizSXFkM8~dbY+IdK21CC{b_$*7Tx0s>%wx-y5}*Hw+S&HLW-$d%9Gr*^{LZi*9B7!$XMnsN)e6rt#km2N-|zL^!O$FQ!z1`|4D&ZzM>6E_XPKdiPJQ1m{5v!C_b7=k2vifNyd{f^l1^Wky%97#lsBoeZ057C|(qw7N>xu`7c}?)0qx>oZBWW+m)X7ca~7zQNnUc+>3)A=c|m%BPOIW?H{fmqSDihW$E8BFsG|g0++Kmxs{uDQYNxb7JA_NigH(IB)seF<F2QYtTSSoJA(OIe6uw6Ps2M2DfYJ`;~ypY+KS?&xyR<2Ph?ytl8-x3_u;_ozk%R(i1p{7Z-w_@--Vc&^ey#1Jj?Cd>}NTi`kSKk_^u+nBg3UwnR4U3BGk{kw6wR8O1N|sW7A{GxheKsZ$B$;3LMdeD}@%HrNx=?>3S{)p2Pg~1v$vQ9CqyYdm_Io^3L;+17mJ8P|PlVJN}huUhM64Pqhrc@10St8P!8CXw^bWbN`l{@9irouQGp4S|vDWzyn{0P(Rg)J_zmE^Pk331Y(cgbzHhxWnAyN$9&^f6KCKup^7|%T4Y6aR)Y7f1U*z7QD^GhNUV1uXYnHXmLj~*K|+7Kf`w1N=(tJVP2GsZ++$x$lIMa4E}cZaq?91f3FqS$Ih<0{DrbrJ@W4M`Z$_3Dty^RRhwe0NIYz|I+K0L53+y}Ui+PKdls*;W)3)zgnmc{DPui8wT3__kKK<{K-a%Z85vWs<y9WEieyN_C3o|{-gA6@Ed=2#$?j;N%Yn@ZayYR1KUwW%OK6Ts>GwC=KDQKdVt!Sn!YxzT0_K?bBI*v=rVEUn-WhD)#_+9&aGVYku{o+*-R*dJUpU@kQkLkZJ|4djH<+b~tW-PCZfyXsf#@zSmubiKO+=sveXyd0A6+un#s$j|`T#Ka-8ba+qGxigG9;EByYZrE!u^5oX#QlSP__|2Fm?n}~?(5>9H!$ZQrf}=EJ>PZqwTbM#+W&@Z|88XAt0Yzl9v0r1XY{_D?bNe;OkvzpPm=rDRBi%HX<Sp8>N}}1cpkH!b(MS?aW2mQ&tJTIaIGJZjp99w^0ZT51pOAio_f$jD~Edgy2tkJrqKKcly>D>4TR4?RGjNh0U7HeZPBy24id`i-j(#T_B$_(oMWg5X7p}{F(b7QS0pEQ%pKnwo1{HWXP(NL-Xgi>=#b8Spe;$alF$0Fm&i(7YeGDs=QoiiNN>LZ31e&vYj3;tIdZFc<cQa5A)y7W_L1>=kA%)B-1etq8!?KIcHG}*;`<#%etG5n!NK>WQR3rw@3LQdd7SL;riEbLP3+r`#J?XAuE)%jmRG+7<xR07ACqy3F-bg`H^s!C(<|{ruH0H(Q91M_7?HY=x=M<5*!8_6KlYN!GO0hp;fsjgG~uy-MvVUi{c$MqhqPypY0tgsXiR*(;k`imP0K>K_Odc3B%MF*CDIl#B5YfRbcHeeD384q-G^9e+fiB`<%ICQUy;NSJ?`o03?~cE8RsAS6R5K72Q^}!S<`GuzmI8tj(xw6iSdkYyMAx`b9MY3#PfV4a++Zp)|+Nbc4oGyb*9ihkLL|<>-%)R(Wc{_`BFSXyLY}1-Th{0d`G!BzcTi<`p#2&LNyWFOv~H-@I|qZ^pe7*Kd+^^F~{^MXF8%eKkDf5dVNAt^Q=7bglluuS^tREalJkxtGW;hdUioyD{^ckdOGO8vqT@p_vx;C^)wsHH&dCvkC!d1WFT)PRIgY)qv$y50!|M)X)5UxFZs(Oz4Zl6ReOttbAz5L%lMlhy&WsDFB|+_-S;a{Nxcxsb*J=Bfa@bR`?7fH@v>=lTOfz_*}r9<x9`uzt@C%0bGr589UOg9<Xhoagt2wqZ!Ot={ddIA)maM9odLi9jP>@^+^mqT--uYsG{GMc=^fMm%i_xdXA5VK=N4o7{^QGnnbDttc-I3rzqf^*-yz{bfiN#46y+Wv%{aG&%NE^e?QMZ`J&-wXBf$E;JCI_f1B2e`_owap;rrb#^rnqK=Xc`OY3o@Ber@sGf%!g<_g=t@SnkW$(Tuh2dt6Ru2)~U%EueQ;d!py9?{)WFS;kS%9O3N=^JapHp{Fu;|7U=HH{N|Qm2s3Oj!=emjq&PX=U$z)@NN4&&)k2@Z1ZO1fopz>6L(?8jDfM7J1>7m^>GXw<~W8CKZ|kbv|pk8+{9L%6+ze~d}1y;q;I|}>YKPtXYO|p-h*`?JOQS$@F2k-^=qo3c=8Q>?=)}WMVsg>;<E^cnG41=_g_ruw^KL8(x+hfO2Su3>sP`nl2<-|X=vKPS6;FYeC4&)Rzg=D^w9B^`$x7<!udfhcS8QbkyzW<E|1+Dj4A)j{Uh_~N$vefq+h}tfON;(b>&#t5q+bdgY`d3`qaK}**xvdn8KNP8xi_u`<J#ipfPT~PpOWzyVlZw0CCcu&;"""
raw=zlib.decompress(base64.b85decode(encoded))
assert hashlib.sha256(raw).hexdigest()=="9d78b98c99005ff7958f60accb7f489133b43f0234efcfa3dad76367c7b19235"
ns,nb=struct.unpack_from("<II",raw)
offset=8+6*ns
assert len(raw)==offset+nb and nb%2==0
signnodes=list(struct.iter_unpack("<HHH",raw[8:offset]))

def dot(u,v): return sum(x*y for x,y in zip(u,v))
def cross(u,v): return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))
def sub(u,v): return tuple(x-y for x,y in zip(u,v))
labels=[p for p in product((-1,0,1),repeat=3) if p>(0,0,0)]
labels += [tuple(-x for x in p) for p in labels]
rules=set()
for k in range(13):
    ms=[j for j in range(26) if dot(labels[k],labels[j])==1]
    for m in combinations(ms,3):
        if dot(labels[m[0]],cross(labels[m[1]],labels[m[2]])):
            rules.update([((k,),m),(m,(k,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)): continue
    ms=[j for j in range(26) if all(dot(labels[i],labels[j])==1 for i in p)]
    rules.update((p,m) for m in combinations(ms,2))
rules=sorted(rules)
assert len(rules)==976
assert all(0<=a<78 and 0<=b<len(rules) and 0<=c<len(rules) for a,b,c in signnodes)

def quaternion(w,v):
    x,y,z=v
    return ((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
            (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
            (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))

# Check the covering group, not just its cardinality. A closest unit lift
# exists. Translating it to the identity gives q0!=0, and comparison with
# (1,+/-e_i)/sqrt(2) and (1,+/-1,+/-1,+/-1)/2 yields the closed chart.
group=set()
for h in product((-1,0,1),repeat=4):
    d=dot(h,h)
    if d not in (1,2,4): continue
    T=sum(quaternion(h[0],h[1:]),())
    assert all(t%d==0 for t in T)
    group.add(tuple(t//d for t in T))
proper=set()
for p in permutations(range(3)):
    for s in product((-1,1),repeat=3):
        M=tuple(tuple(s[i]*int(j==p[i]) for j in range(3)) for i in range(3))
        if dot(M[0],cross(M[1],M[2]))==1: proper.add(sum(M,()))
assert group==proper and len(group)==24

bits=list(product((0,1),repeat=3))
todo=deque((2,tuple(i-1 for i in bit)) for bit in bits)
leaves=[]
counts=Counter()
for (code,) in struct.iter_unpack("<H",raw[offset:]):
    assert todo, "trailing nodes"
    N,c=todo.popleft()
    assert N<=64
    if code==65535:
        for i in c:
            assert (2*i,2*i+1,2*i+2)==(2*i,2*i+1,2*(i+1))
        todo.extend((2*N,tuple(2*i+b for i,b in zip(c,t))) for t in bits)
        counts["eight-way split"]+=1
    elif code==65000:
        mins=[max(0,i,-i-1) for i in c]
        assert (N+max(mins))**2>2*N*N or sum(mins)>N
        counts["strict chart exclusion"]+=1
    else:
        if 1<=code<=169: kind="direct"
        elif 170<=code<170+len(rules): kind="hull"
        else:
            assert 2000<=code<2000+ns, ("gap or unknown code",code)
            kind="two-sided sign split"
        counts[kind]+=1
        leaves.append((N,c,code))
assert not todo, "missing children"
print("Published tree decoded; root coverage and split structure:",dict(counts),flush=True)

samples=list(product(range(3),repeat=3))
@lru_cache(None)
def rotation(N,c):
    # Interpolate each polynomial numerator and its common denominator.
    # Tensor Bernstein weights are nonnegative and sum to one on the
    # closed cube, so the normalized rotation is in the convex hull of
    # the 27 matrices M_i/h_i when all h_i>0.
    values=[]
    for t in samples:
        v=tuple(2*i+b for i,b in zip(c,t))
        values.append((4*N*N+dot(v,v),)+sum(quaternion(2*N,v),()))
    data=np.array(values,dtype=np.int64).reshape(3,3,3,10)
    for k in range(3):
        a=data.swapaxes(0,k)
        e=a[0]+a[2]
        assert not (e%2).any()
        a[1]=2*a[1]-e//2
    z=data.reshape(27,10)
    assert (z[:,0]>0).all() and np.abs(z).max()<2**18
    return z[:,1:].reshape(27,3,3),z[:,0]

A=np.array([[4,2,4],[4,-3,-6],[4,7,-2]],dtype=np.int64)
def replay(H,verbose=False):
    # Work with X=H*A+Delta; changing common scale leaves the product fixed.
    # Every component of Xn, cof(X)m, and det X is multi-affine in Delta.
    assert 1<=H<=256
    X=H*A+np.array(list(product((-1,1),repeat=9)),dtype=np.int64).reshape(512,3,3)
    XT=X.transpose(0,2,1)
    Y=np.stack([np.cross(XT[:,j-2],XT[:,j-1]) for j in range(3)],axis=2)
    detlo=int((X[:,:,0]*Y[:,:,0]).sum(1).min())
    if detlo<=0: return False,("det",detlo)
    @lru_cache(None)
    def box(side,v):
        pts=(X,Y)[side]@v
        return tuple((int(l),int(h)) for l,h in zip(pts.min(0),pts.max(0)))
    @lru_cache(None)
    def corners(side,v):
        b=box(side,v)
        w=np.array(list(product(*b)),dtype=np.int64).T
        assert np.abs(w).max()<2**26
        return w
    @lru_cache(None)
    def gram(rule):
        P,M=([labels[i] for i in g] for g in rules[rule])
        assert all(dot(p,m)==1 for p in P for m in M)
        tests=[]
        if len(P)==len(M)==2:
            for t,(a,b) in enumerate((P,M)):
                assert a!=b
                tests.extend([(t,a,sub(a,b)),(t,b,sub(b,a))])
        else:
            side=0 if len(P)==1 else 1
            n,=(P,M)[side]
            G=(M,P)[side]
            d=dot(G[0],cross(G[1],G[2]))
            assert d!=0
            for i in range(3):
                co=cross(G[i-2],G[i-1])
                tests.append((side,n,tuple(x if d>0 else -x for x in co)))
        return all(sum(min(x*y for x in a for y in b) for a,b in
                       zip(box(side,v),box(side,w)))>=0 for side,v,w in tests)

    for N,c,code in leaves:
        R,h=rotation(N,c)
        # |entry| bounds in rotation() and corners() ensure every NumPy
        # product and reduction below fits int64. Cross-multiplication of
        # the two systole witnesses is done with Python integers.
        def image(side,idx):
            return R@corners(side,labels[idx])
        def length(side,idx):
            p=np.abs(image(side,idx)).sum(1).max(1)
            a,b=0,1
            for x,y in zip(map(int,p),map(int,h)):
                if x*b>a*y: a,b=x,y
            return a,b
        def verify(rule,branch=None):
            if not gram(rule): return False
            for side,g in enumerate(rules[rule]):
                if len(g)==1: continue
                pos=[True]*3; neg=[True]*3
                for idx in g:
                    t=image(side,idx)
                    for k in range(3):
                        plus=t[:,k,:].min()>=0
                        minus=t[:,k,:].max()<=0
                        if branch is not None:
                            atom,nonnegative=branch
                            if atom==3*(13*side+idx%13)+k:
                                if nonnegative==(idx<13): plus=True
                                else: minus=True
                        pos[k]&=bool(plus); neg[k]&=bool(minus)
                if not all(p or m for p,m in zip(pos,neg)): return False
            return True
        if code<170:
            i,j=divmod(code-1,13)
            p,b=length(0,i);q,d=length(1,j)
            ok=p*q<=3*detlo*b*d
        elif code<2000:
            ok=verify(code-170)
        else:
            atom,minus,plus=signnodes[code-2000]
            ok=verify(minus,(atom,False)) and verify(plus,(atom,True))
        if not ok:
            return False,("unverified leaf",N,c,code)
    if verbose:
        print("All leaf inequalities replayed at exactly 3; determinant lower bound",
              Fraction(detlo,H**3),"; radius",Fraction(1,H),flush=True)
    return True,None

ok,why=replay(256,True)
print("Independent all-orientation replay at published radius:",ok,why,flush=True)
if ok:
    # Quantify how far the SAME tree and witness labels reach. A checker
    # failure is only a failed certificate, never evidence of product >3.
    fail=0;good=256
    while good-fail>1:
        H=(good+fail)//2
        ok,why=replay(H)
        if ok: good=H
        else: fail=H
    assert replay(good,True)[0]
    if fail:
        ok,why=replay(fail)
        assert not ok
        print("First rejected neighboring reciprocal radius:",fail,why)
    print("Independently certified for all R in O(3) and all |E_ij| <=",Fraction(1,good),
          "in R(A+E). This tree covers a shape neighborhood, not the global KZ root.")
```
