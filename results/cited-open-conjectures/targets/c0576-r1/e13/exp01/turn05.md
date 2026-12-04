```python
import base64, zlib, itertools as it, math
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

blob="""c-o~~*>+<w2(yHf)BpeC$sPj&J7@aPY142qn-DkyJio^A*TMUdCB`pbg$DFG2KsX(iTZEVsdmrCXmq&0V;o4}#B$!h+CZdJU@H+`BDda68jb?porwo_>?DG+CV~`3JiVKb><<#(aPt)l4?(7mQqg-iSq@<jLYC|#5S@#Cf`^!+%+$j2<>w=e;DP1-uQ0PB5YQ&k>?a)qj|${C&3L%X#W%ItWh5eGaA@p6en4q1{R=7PKSi*1X@?Bh>WG%3g&;fvQiQuoW9Up|8xIyWixVB%hFv`5ciE#vgP|(P=-q<|Hpl?o96KygXqRI?s!oa@yu0gyNOtTx4qD3*Bd8?eVbNHM3~x`sD!f}FTvg_uA1tK2_O8{Ccmv)bdVr#1(~={KHb_nN3=FGSpj37*N27^jInM^(VUm{!&hUv5<FOKxVMv8!IX5VZ+PfT*`(S^n$gbv`MLdd3yfx=3bhs0lf7D#w$`fX36SW;Vw)gy=X6Kea@NJ$ZFFq1;9;W*%+b#9l-}qJ2t4iEG&{6h}ve(ufr(nLRs{tJ|g<wm_5OgH5I3ZEn=v^dK;iy8KB#JhtVh;So6QNtKg0JON?Tn)(+G#@ebL1w3)()4H=$TCJtSPi)Js(yx=T;)k&LtPkWt<x3S$B@T7F!0uh!NZF-1PIJ*LDnmDsxj_iFesR)5VadAB(jfJN~{q$F$mVhGaRTdR99C=;3XIor3T#BjG?54^$G76?PJumo#>)Ze44#u|qQ%9YN)#clF3A)l$)|NV&B<;y`D)oO@b3vIFi)6mN$Bjqghg)m1JeKhJ^Hvq6a9>-SnmvBYJ>U5+w>?+$~lMBpSH(}yg1Yp_0pIJ#+~Vtw^yg1JhNdz6$2^B`vUT?AtK^lvz|egA>N5-T`0<GHNaUuhQJ=_puu0h+ZAa$AFux5u2=N^pkEu~9!Gv^<k(m1Z|*x$WEeeJTnu-)^1FWjnp$$h_qC(roHnNUSlB%tkqych69aoG*h+@9<_do)`QINkTI+EE457NL90RRm*mN43X{gaDu!96rDq7;x{(48O%MFyd8*39rGE-{|7u>>X^gT?&pYh`6)|oO^sI(K@&%M_W?!;N-OZy&t@tr_KA8PgyNdjP9JHkMKw+E|7U}O>37pa&-9TWSuy0e$=EXFMn}Pr8yy9E?Q|4-xJHNOiE17^V|~bbW9Bt7H#3fAOQl4~mO6=oEvb3Xkspo<ZB{PoSSfR>&^jW6-s_0RQ^Oo{E-i~56v&VzVySg3Jk=n2-v0iz8%i|=W!PzG%N1uvagW1txr_G|OMihP?hO)(QnPRsb5=oV@~RlW0@bf~8M@rjNi2B<dB{>C?7wz5yo?KGEg_#Db>Mh5pkup=5?kRbA)zg2To4%=-kve>h#^NEdxjiq($HNY5E!f$Ui2QxH$psS$Q(sOsu{9J2IRX$1}BTTHY@}YM%N(0+{vQ^r9_;FxwKU^N3~b!*34?Aavr0b?o1R3Ml;<NIv8{?XO#J+P(*4=HEUrRG^LJpYk<abN{Kif&8C0oit0`!IUKuF>CFTi9jU9qPZJh__@F-Cfj4z=@Of>D9%W+xgOQg`FHV7!O6J{`bS(F|CNfu_YI(Tj*eJ_Gxt3Xy`yi5_JQWIL5DPl%JLjjpO9{QFetnze2A_G9cpzFW0gsNKUR+C<JXAVW-p@ydiruNA9VdG@dVbk%SeR15XUXVyGOvd8)q$TkED#J}t!qnjtsU=6qQr(X++a8$90gEK_t6YjQ6?$e40SsL&ZkXLx{2r{<gJWF+|3cC`EJ(Op?RXkKB!hoUmX;jVf#rZOBI!&b9!E#Dr%PN|5ufS4HxpqyNrUhet!}lv^AI296N+#T3XF`stT_@$zP+-T>b@IDtkK;!c8|=uFjl0Onim@V3WFTQ3nqY?x~xIr()c41~V;TyUKpGFkKg^ERf;80bXlhm4L>Qi${m+o`pXpFhsV`T}3@E$wDT^Pki02W6l~E^NYMDTNWXKGt6eLeMnel8J8hT>IqFyrwYV7O}iE?fBQ2e*0LfEI;u|l{mEvD<d-EYu=K+HZN_zl>)ZD~pC#AANsH#cq6R4(`~X?|^V(CLGuGQ>hV$xf{<xujz3{h3hU@+G-~S}=4=fW75C"""
decode=lambda s:np.frombuffer(zlib.decompress(base64.b85decode(s)),dtype=np.uint8).astype(int)
W=decode(blob).reshape(275,50)
low=decode("c-muO{{NqW;XlLw|NohpfNUhd`hR2s0Cm_28U")
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
F=[1<<p for p in range(8)]+E+H
Q=W@np.array([m&1 for m in F]); S=W[:,:8].sum(axis=1); K=(3*S-1)//4
keep=np.flatnonzero(low!=255)
assert sum(K[keep]+1-low[keep])==17
for i in keep:
    print("orbit",i,"q",Q[i],"packing numerators",[(m,int(v)) for m,v in zip(E+H,W[i,8:]) if v],
          "slack numerators",W[i,:8].tolist(),"k",list(range(low[i],K[i]+1)))
G=[]
for x,y,z in it.permutations(range(1,8),3):
    if x^y==z: continue
    for t in range(8):
        g=[t^(x if p&1 else 0)^(y if p&2 else 0)^(z if p&4 else 0) for p in range(8)]
        G.append([F.index(sum(1<<g[p] for p in pts(m))) for m in E+H])
G=np.array(G)
n=107
U=np.eye(n,dtype=int)
v={m:U[j+1] for j,m in enumerate(E+H)}; v[255]=U[0]
a=v[255]; mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[]; rhs=[]
def cut(x,d=0): rows.append(x); rhs.append(d)
cut(a,4);cut(a-sum(mu))
for m in E+H: cut(sum(mu[p] for p in pts(m))-v[m])
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<h^e:cut(v[h]-v[e]-v[h^e])
for e in E:cut(a+2*v[e]-sum(v[h] for h in H if h&e==e))
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-v[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
C=sparse.csr_matrix(np.stack(rows)); d=np.array(rhs)
blocks=[]; vals=[]; ends=[0]
for w,q,s in zip(W[:max(keep)],Q,S):
    ims=np.unique(w[G],axis=0); rr,cc=np.nonzero(ims); t=len(ims)
    blocks.append(sparse.csr_matrix((np.r_[np.full(t,q),-ims[rr,cc]],
        (np.r_[np.arange(t),rr],np.r_[np.zeros(t,dtype=int),cc+1])),shape=(t,n)))
    vals.extend([(3*int(s)+3)//4]*t); ends.append(ends[-1]+t)
O=sparse.vstack(blocks,format="csr"); od=np.array(vals)
def exact_dual(B,r,c,res):
    raw=-res.ineqlin.marginals
    inds=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[u]).limit_denominator(10000) for u in inds]
    D=math.lcm(*(f.denominator for f in ff)); yy=[int(f*D) for f in ff]
    assert max([D]+yy)<10**13
    y=np.zeros(B.shape[0],dtype=np.int64); y[inds]=yy
    assert np.all(B.T@y<=c*D)
    return Fraction(int(r@y),D)
for i in keep:
    w=W[i,8:]; q=Q[i]
    active=[T for T in E+H if sum(ww for m,ww in zip(E+H,w) if m&T==T)==q]
    # Subtract formal Y_T components for these T. An unbounded residual
    # would mean the obvious zero-offset directions did not span the face.
    coeff={}
    for T in active:
        coeff[T]=v[T]-sum(u for t,u in coeff.items() if t&T==t)
    resid={m:v[m]-sum(u for t,u in coeff.items() if t&m==t)
           for m in E+H+[255] if m not in active}
    offset=q*a-sum(ww*v[m] for ww,m in zip(w,E+H) if ww)
    pos=[m for m,ww in zip(E+H,w) if ww]
    print("orbit",i,"unbounded-direction coordinates",active,flush=True)
    for k in range(low[i],K[i]+1):
        B=sparse.vstack([C,sparse.csr_matrix(np.stack([v[m] for m in pos]+[offset,-offset]))],
                        format="csr")
        r=np.r_[d,[2 if m in E else 4 for m in pos],k,-k].astype(int)
        # Separate earlier first-obstruction cuts, sharing them across
        # objectives at this k. Every finite bound uses a checked exact dual.
        def opt(c):
            global B,r
            while True:
                rr=linprog(c,A_ub=-B,b_ub=-r,bounds=(0,None),method="highs-ds")
                if rr.status==3:return None
                assert rr.success,rr.message
                if ends[i]:
                    viol=od[:ends[i]]-O[:ends[i]]@rr.x
                    bad=np.flatnonzero(viol>1e-7)
                    if len(bad):
                        if len(bad)>32:bad=bad[np.argsort(viol[bad])[-32:]]
                        B=sparse.vstack([B,O[bad]],format="csr"); r=np.r_[r,od[bad]]
                        continue
                return math.ceil(exact_dual(B,r,c,rr))
        bounds={}
        for m,c in resid.items():
            l,u=opt(c),opt(-c)
            bounds[m]=(l,None if u is None else -u)
        print(" k",k,"a-residual",bounds[255],
              "unbounded residual masks",[m for m,t in bounds.items() if None in t],
              "edge residual intervals",sorted(Counter(str(bounds[m]) for m in E if m in bounds).items()),
              "plane residual intervals",sorted(Counter(str(bounds[m]) for m in H if m in bounds).items()),flush=True)
```
