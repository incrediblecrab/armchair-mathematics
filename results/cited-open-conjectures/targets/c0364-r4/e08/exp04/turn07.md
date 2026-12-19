```python
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import base64, json, re, zlib
import numpy as np

start = monotonic()
# Exact support facets and multiplicity-one faces computed in turn 6.
data = """c-n252eRBc4n;R4S22gRxV-;u_*}3hF=+mjTfATZk-_)(?_YQQ@%sP$d;jPDT`SGqgpK6xRc>D8whi4uayPzGe%rZojl02z;C9Ae7Tm)3yxS)a2gTpVt(1v}AHmJ1?1YuH5Z?d%C$2kv5QfkX!mW#q@Th1d_=&xV;OASqg)m>|A*}Nk!gBqa;J3Rxhx=vKAHP!kyw^sV4Q(PVOWaQJi{VV9dADcPe#_@V=XExMKiKv={z-XQSSTM{`+YNaQYJ@OD1PzMjr1XeorMq5tBB{U?ZWd}ewWZr^7DohZ4=*4TB6xPTko~g{CwCTeyQHB_NDrb;5QZf6aS#B+IlI6wmvOsTC`cxM)A8Ezm4o!<yY2cCj5TaleAfrpS*Wh)n-iYSoU!L!N_JZ&$><YC&_=E_GP+1f%sV~8zWz4JuRF0-%mSC{#oaj;}&^M<{K6w)NrM%UA|s1UL{{Xv@7I#Wgjo^LcW4a{R-YQ&-HpW-yww1+7&}>iGQ1OEOvo!4cH~es(*91eDtoeAO_dV<xA`?@l$&&S17@!e8u8YYF7%mvt14;I{V2<KP?Juy>VdfzSW?e6Nk0zdx3M8TCSDf=9AO7#n?I7r_$iY``Rnq`;_<!SAchMZ>J}BCErto8~rwKznN>mPpDpa2;B$fg_uK0#-}ckLh)jX-{vCH2|X0fPh7D}TGh9bSzm)IItO7%xT&RHv`=qHrf|iY3-`~_F@bS*S+eBfy|8afgHL{=UAr_GVay@SxZu79*7Mr~^Lr}2Bl*sc?lI(3oTOf>W{eM(j1S4EG=ybH%dRJ>i0vhMU$udBS2@u(Y_1LcVGkzS;9abayJ9Ao3_^|(9Z9R>gXQ{YsFM%Q$WF$BxZ&)IwWcOf6wYd$Ii*HErA)5u#Utu!DdyDfFNq+CTi2!3g7T8oklDVP0%UkK`G(ApAV<VvmYgbUv$3tuB&FFWrkw{W&H7@Wt(I172dN8X+GnV6=j^le;(im_una!2<RCEypAl*Czt8qFK|VW|vSm307eaFOSwoSG_{@En0iOjaBxe&!516+ZTSnB$?6DUd(aCf}?<h`3=u-v>zbWDZDe1-yN9qv^YJ7Hw|48h7$})$NVX*6(xOBoZ`JWadQ{1E4bdOZA%^c;f_rUb=8x$}5wt>zVdbB|^r`CY`I3f#ImG18ia_SW`@llTD(QNjf%hf7fAX}_ATUcSU=2C%-bzYcbah(W+C>6@EKzxs=B7ce!J1*jbFA7xmFmt{33~l@L3=z3}{x^)`*gcc6DGOC&2&<*&CN@mCL5hkKV;DP{E`6{8zdg(I#?Gvh*C;43?9!tfJ}w8x1ek4lWk}$Qm@;~CS9P*+g|ljcPG;zhfYB_--s6NcX1c`WZ#q#1Z#H#|F%rO^6(=+%^khY#I_7g0Q8f@V$9$Zo5=F5wn-4cVR05b%L1^+eR-$rU<{8W6Upl;!S;{lU>M#WPR~vqr3E)aQHYUtipmx9gI8M>a9F}pHZ{&(rY`>z}8R1wqYhK4?cB`_0TyRZHOQ9ulziCWtn&`wUT=E@rB91zZlLYXLlfxQgnZ~H6PW0dibnp6ve=9*eW0>pH`KgjL<GUWi;?Q?~#_1Ki?r|lHSh9S^&CmQJ+*+soaWk{|-<X)ERQBwLF<Rz&$3zcB^53}P+7{4%V*+8#_x-ZGn~dgv^5v?Sa4zsP#-t29)*|~muI}DnW0Fd_?{8zT{E*(UGH!a;D{tTO(Ky0`?B^b5Ws35y$KhhW`N2@-Kes$leNx7{<-^ICe}DMH?}-qZ`a|->@T-z<RgTv<Xg4LxfPUdYVYfT-Ru~n@3q)DW0;m?40GZ6Pq;@6237{NMAbx;OVsLE%!pa9pBC0lf0ZO|tEg`~KE%5?G9NFdz5aiO#sXV;Td=S)Qm}fMnv_I|9h=@|q3-pn$A3&V6X%C|PFDAW!5}TU<BBZSB1tNhn%`*^jaq|qtU_Wh&_^d*CfE-3;I{`%*>;=eDM6`F)5KD-C(yaii6DOeMSmzl8<?iPhR3WoW$@j%-#0RLvJ{1=?Knc{X61xHHGW*+LNW~;a6$`(+ba^SoRKNA|1G>NOGJxEkV-2v_m!=s_C6%&t$SNQREmS>0!TbS~WBm#g+35>(B|G;5)Eg!DX^EniO8y6^&HQ5mRJDe85AsE^DoH?7!9y(+`ft-4z{uJJkbBFr1TU3<9)O$FRHr=%J5iZ=0EsG=GETXb7>{&Spiv-K6)qEybh#HuBi!8p;e}AZrUD9zL*&_%jT))OItP%KWv4R`#pw*7%XtPlLqU52MwA!8#gmGtq<%#=Q<+AJ;)3c#;35!y2>j|yq=+i5XIUKyxhWnjNSE=>NVH<-MF<I29!?0}t%CE1kd(Nyw*Z&)LDhsD$s|^-&Je*{T)$B1&RUQkgq`BWxP#22wGd&bfLE)IFQv~S6@jbMGMC9gg#|XG$Xpb7Aj1r)1wt%c+g&PCFn6Z}S|bvYN^}^Pkdq^GbzmEoRMjsS`BD|YiV+W$)Mtzw5EP6jta_~u%RCZ;pn0C^VlIN|D!fZYXvB5(C<<n1uqfTgSg9|(szn8UNkcW7rvX$;uz|5y99uyQT9TeY@>H`{e+G%9*~-`n<UV<HDFX3hxf@!bB2vM?zbZCVc965VnzH^1redjl2FdUvGb|thCS&*uNEbq{NQj(3x-lFwE~nFhsl-$bED$kM)2b<<QC3?_>?Lq?wTt}YiptANwXK4(!ZYO%6{<3?HlwI@idv**>V~Gu5Svw<MnGta>e;sSUT))6pCK3Jx8nN=Gd)`#Tw!{Mk4^NpG4k00M?{t_MLlpNYAJ?}3@Vt&RVb~=vJ~tt-LPu#=&2-HQE@c(#(I<~iLd4E&jzf11D=^zk-yRcxAL^QL_Dm5&coRQ1z{HofibA@P897jmjhNeZ*MLujG7dZRyZrJsj-+~nwzM+sfVHgQ#m(6irQ2K!+UQEKW^WZA$wEDZ!qpdG{W5~ij;*IjJ?n|B2c<dYA$Jq6)N*#LNZc)Y38uQgaIY79WKopf(;J8x3di<5&F`P*?Q=Z<|kN=N_Vg4vl*ra%+6kHrrAV2l!z1B8`^*=CiT##CywgWzYdt18&9P=#R^qE4VaRLL_;TF^`7F0;HJlqsQ(4ZTk|`Em8zXu%|bP0ZMNRv<aD?i)pu5?ZB}F-I36og-f;ScW?k)$Q*B6GC*G`}IB-l$f#kq{N$<qVcyZZq!gNaU+y~{2nsmpB99CzpxV78)3$L^*C!f8l_)f?E*l`;nV8QjGr4)GJ1hFz&m<cBtqphma{KRpS{a%I_cbqG{lVI&dX~uC_;&@cIyW_ZR3Y&fnXB&0j3r^6pzGXXCy);K#$ur^9DU>Ys^_)wXRxXgGj_&uwi@gjUIHhg=*r%yXZ2Np9M(&*KwkcNDhS%ot%5vb1ZusTr!3iyvDrX#xCp|@#$B)RqG3&|45sGto@ucU(TIHlj>Dk{Hk+*giqjmjwxFjoQV<M%6J@C2@JXyhW;@R2r@qv@iklTqj#itX;i1f;I;Dl3O&-vJFN*{dUr}l<^;KACd54?B%S>nL;D*bV<fXVr<`FLIbkPoGvvp>r0xL)f&<RA6=^0B|(ot3Rm+*_Zp<K$&4C=OgCf6B8Yz0aNd69w!+VZ&)QoSw%&@MwRi*m3>Yr=IqJD|Nj=o;Xey&-*IGRn=fSJ|3Bl`7Pi&?v#JOUkX-Se?QaX@y;img-`bGzu=v_T65M;JZ5Y74?N|QPvKRbbnNdPWn4bz>lv-a&_3|-2aFvjCc0S8`P7Z^gHNxA@Vwh0zxs1b+vGsj$whzj+4eCUzg8aHaf+?17qksmHK(p^#c4TxQB}Im*F(0~`{`y^dIusAZs$hXQ`A#?e*Hp)7EPd2OQ%lc1E>3c{rbi64HrN5q1uk`xerbeQl@zI;#Azxo%{DXp2s#E3ZXq6^C{`7y`mmC(LTTOd~m%jHh1h#fvM!V%~wUCX6NOHT9F!2wM^23Zu`K4YW)L8jd6;%4^BU2f6iTSy^vD#r}thIG3uZA6!#BKXGmff!P5-qpFJRR6;N24-tda-?ccxu;V|v*"""
S, FM = json.loads(zlib.decompress(base64.b85decode(data)))
S = np.array(S, dtype=np.int64)
assert S.shape == (76,11) and len(FM)==479
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
BIDX=[list(bits(m)) for m in FM]
F=np.array([S[ii].sum(axis=0) for ii in BIDX])
def plus(xs):
    xs=list(xs)
    return "(+ "+" ".join(xs)+")" if len(xs)>1 else (xs[0] if xs else "0")
def logic(op,xs):
    xs=list(xs)
    return ("("+op+" "+" ".join(xs)+")" if len(xs)>1 else
            (xs[0] if xs else {"and":"true","or":"false"}[op]))
X=["x%d"%i for i in range(11)]
def lin(r):
    return plus(x if v==1 else f"(* {v} {x})" for v,x in zip(r,X) if v)
Z=CDLL(find_library("z3"))
def fn(n,ret,*args):
    f=getattr(Z,"Z3_"+n)
    f.restype,f.argtypes=ret,args
    return f
P=c_void_p
cfg=fn("mk_config",P)()
mk=fn("mk_context",P,P)
ev=fn("eval_smtlib2_string",c_char_p,P,c_char_p)
def smt(ctx,cmd):
    res=ev(ctx,cmd.encode()).decode().strip()
    if "error" in res:
        raise RuntimeError(res)
    return res
def init(sort):
    ctx=mk(cfg)
    lines=[f"(set-logic QF_L{'R' if sort=='Real' else 'I'}A)"]
    lines.extend(f"(declare-const {x} {sort})" for x in X)
    lines.extend(f"(define-fun s{i} () {sort} {lin(r)})" for i,r in enumerate(S))
    lines.extend(f"(define-fun f{i} () {sort} {lin(r)})" for i,r in enumerate(F))
    lines.extend(["(assert (>= x2 1))","(assert (>= x5 1))"])
    assert not smt(ctx,"\n".join(lines))
    return ctx
real,integer=init("Real"),init("Int")
def check(ctx,cond,ms,model=False):
    ans=smt(ctx,f"(set-option :timeout {ms})\n(push)\n(assert {cond})\n(check-sat)")
    val=smt(ctx,"(get-value ("+" ".join(X)+"))") if ans=="sat" and model else None
    assert not smt(ctx,"(pop)")
    return ans,val

def hook(d,t,m):
    g=tuple(x-y for x,y in zip(t,t[1:]+(0,)))
    f=[1]+[0]*m
    for i,x in enumerate(d):
        lo=max(0,d[i-1]-g[i-1]) if i else 0
        hi=min(x,g[i])
        if lo>hi: return 0
        f=[sum(f[j-k] for k in range(lo,min(hi,j)+1)) for j in range(m+1)]
    return f[m]-f[m-1]
def lr(A,B,R):
    A=A+(0,)*5
    if sum(A)+sum(B)!=sum(R) or any(a>r for a,r in zip(A,R)): return 0
    @lru_cache(None)
    def row(i,u,v,p,q,s):
        if i==8: return int((p,q,s)==B)
        d=R[i]-A[i]
        g=A[i-1]-A[i] if i else R[0]
        if d>g+u+v: return 0
        zlo=max(0,d-g-u)
        ans=0
        for z in range(zlo,min(d,q-s,B[2]-s)+1):
            for y in range(max(0,d-z-g,d-z-B[0]+p),min(d-z,p-q,B[1]-q)+1):
                x=d-y-z
                ans+=row(i+1,x,y,p+x,q+y,s+z)
        return ans
    return row(0,0,0,0,0,0)
def verify(model,tail):
    pairs=re.findall(r"\(x(\d+)\s+(\d+)\)",model)
    assert len(pairs)==11,model
    x=[int(v) for i,v in sorted(pairs,key=lambda p:int(p[0]))]
    A,B=tuple(x[:3]),tuple(x[3:6])
    t=(sum(x[:6])+3-sum(tail)-sum(x[6:]),)+tuple(x[6:])+tail
    base=[]
    for cells in combinations_with_replacement(range(8),3):
        d=tuple(cells.count(i) for i in range(8))
        r=tuple(v-w for v,w in zip(t,d))
        if min(r)<0 or any(i<j for i,j in zip(r,r[1:])): continue
        w=hook(d,t,1)*lr(A,B,r)
        if w: base.append((r,w))
    assert len(base)==3 and sum(w for r,w in base)==3
    tri=lambda p:tuple(3*x for x in p)
    table=[]
    for z in combinations_with_replacement([r for r,w in base],3):
        r=tuple(map(sum,zip(*z)))
        d=tuple(v-w for v,w in zip(tri(t),r))
        table.append((r,lr(tri(A),tri(B),r),hook(d,tri(t),3)))
    assert len({r for r,u,v in table})==10 and all(u*v>=1 for r,u,v in table)
    bound=sum(u*v for r,u,v in table)
    assert bound>=11
    off=B[0]+2
    print("CERTIFIED: (lambda,mu,nu)",((off,)*3+(2,)*3+(0,0),t,
          tuple(off+x for x in A)+tuple(2+x for x in B)+(2,1)),
          "blocks",A,B,"base",base,"tripled",table,"H(3)>=",bound,flush=True)
    raise SystemExit

def profiles(tail):
    L=[]
    for cells in combinations_with_replacement(range(8),3):
        d=tuple(cells.count(i) for i in range(8))
        if d[6:]!=tail: continue
        for j in sorted(set(cells)):
            if not any(d[:j]): continue
            g=tuple(max(0,x-int(i+1==j)) for i,x in enumerate(d))
            if g[6]<=tail[0]-tail[1] and g[7]<=tail[1]:
                L.append((d,j,g[:6]))
    D=np.array([d for d,j,g in L],dtype=int)
    G=np.array([g for d,j,g in L],dtype=int)
    H=D[:,1:6]@S[:,6:].T
    loss=[[sum(1<<int(i) for i in np.flatnonzero(h<q)) for q in H] for h in H]
    tot=f"(- (+ {plus(X[:6])} {3-sum(tail)}) {plus(X[6:])})"
    tau=[tot]+X[6:]+list(map(str,tail))
    gap=[f"(- {a} {b})" for a,b in zip(tau,tau[1:])][:6]
    skipped=Counter()
    for ids in combinations(range(len(L)),3):
        a,b,c=ids
        u,v=D[b]-D[a],D[c]-D[a]
        if not any(u): continue
        j=np.flatnonzero(u)[0]
        if np.all(u[j]*v==v[j]*u): continue
        hh=H[list(ids)].max(axis=0)
        gg=G[list(ids)].max(axis=0)
        if sum(np.all(H<=hh,axis=1)&np.all(G<=gg,axis=1))>3:
            skipped["fourth_forced"]+=1
            continue
        ls=[loss[i][a]|loss[i][b]|loss[i][c] for i in ids]
        lost=ls[0]|ls[1]|ls[2]
        eligible=[[j for j,m in enumerate(FM) if not m&l and m&lost] for l in sorted(set(ls))]
        if not all(eligible):
            skipped["no_eligible_face"]+=1
            continue
        fv=[int(sum(hh[ii])) for ii in BIDX]
        support=[f"(>= s{i} {v})" for i,v in enumerate(hh)]
        support.extend(f"(>= {g} {v})" for g,v in zip(gap,gg))
        # Every common point face must be missed by an *integral* slack of at least one.
        center=[f"(>= f{j} {fv[j]+1})" for j,m in enumerate(FM) if not m&lost]
        exclude=[]
        for i in range(len(L)):
            if i in ids: continue
            exclude.append(logic("or",
                [f"(<= s{k} {H[i,k]-1})" for k in np.flatnonzero(H[i]>hh)]
                +[f"(<= {gap[k]} {G[i,k]-1})" for k in np.flatnonzero(G[i]>gg)]))
        eq={j:f"(= f{j} {fv[j]})" for js in eligible for j in js}
        yield (tail,tuple((L[i][0],L[i][1]) for i in ids),
               logic("and",support+center),logic("and",exclude),eligible,eq)
    print("hook tail",tail,"structural exclusions",dict(skipped),flush=True)

# First rerun every nonstructural profile of BOTH shards that had timeouts.
# Use an exact rational relaxation with the integer margins preserved.
stats=Counter()
hard=[]
for tail in [(1,1),(0,0)]:
    for case in profiles(tail):
        _,lab,linear,exclude,elig,eq=case
        cond=logic("and",[linear,exclude])
        ans,_=check(real,cond,130)
        if ans!="unsat":
            full=logic("and",[cond]+[logic("or",(eq[j] for j in js)) for js in elig])
            ans,_=check(real,full,220)
        if ans=="unsat":
            stats["rational_unsat"]+=1
        else:
            hard.append(case)
    print("first pass",tail,dict(stats),"deferred",len(hard),
          "elapsed",round(monotonic()-start,1),flush=True)

# Tighten hard instances by filtering individual base faces with pure LP.
# All eliminated branches must give exact UNSAT. In particular UNKNOWN
# never eliminates a face. Then split the smallest remaining disjunction.
remaining=[]
for num,case in enumerate(hard):
    tail,lab,linear,exclude,elig,eq=case
    if monotonic()-start>258:
        remaining.extend((p[0],p[1]) for p in hard[num:])
        break
    smt(real,"(push)\n(assert "+linear+")")
    names=sorted(eq)
    cmd=["(set-option :timeout 85)"]
    for j in names:
        cmd+=["(push)","(assert "+eq[j]+")","(check-sat)","(pop)"]
    ans=smt(real,"\n".join(cmd)).splitlines()
    assert len(ans)==len(names)
    keep={j for j,z in zip(names,ans) if z!="unsat"}
    es=sorted((sorted(set(js)&keep) for js in elig),key=len)
    assert not smt(real,"(pop)")
    if any(not js for js in es):
        stats["individual_faces_unsat"]+=1
        continue
    groups=[logic("or",(eq[j] for j in js)) for js in es]
    full=logic("and",[linear,exclude]+groups)
    ans,_=check(real,full,1500)
    if ans!="unsat":
        ans,model=check(integer,full,2500,True)
        if ans=="sat": verify(model,tail)
    if ans=="unsat":
        stats["filtered_unsat"]+=1
        continue
    core=logic("and",[linear,exclude]+groups[1:])
    solved=True
    for j in es[0]:
        branch=logic("and",[core,eq[j]])
        ans,_=check(real,branch,500)
        if ans!="unsat":
            ans,model=check(integer,branch,800,True)
            if ans=="sat": verify(model,tail)
        if ans!="unsat" or monotonic()-start>262:
            solved=False
            break
    if solved:
        stats["split_unsat"]+=1
    else:
        remaining.append((tail,lab))
    print("hard",num+1,"/",len(hard),"eligible face counts",list(map(len,es)),
          "resolved",solved,"elapsed",round(monotonic()-start,1),flush=True)
print("FINAL hook left-factor audit:",dict(stats),"unresolved",len(remaining),
      "explicit (tail, (deficit, zero-based row of 2) triples)",remaining,flush=True)
```
