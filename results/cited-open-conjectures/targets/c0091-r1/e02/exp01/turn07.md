```python
import base64, zlib, time
from functools import lru_cache

setup = r"""c-oyA+iu%9_T68hdNGD*Gp_BpldNTC9y$|Xffidd#ms|N4JeUzXjzx&mNZW0+xHw&vLq)n3#@=xB*k;T@Em5a$&$!Yh0Ka1+2@vu(j+UaG)qJo6f~7tR2IBYNu1LliF_5C$w0#e$$l>bz0g2@Ov)IrQ6V?H+!sOt79sCTX&_Qw-0hX$?EV7NK|L;Hly1~s(!BJ6ejxL_`4pE?`orS66{iD0Z279l?MJd2SnxdD0g&}*CiwX5adh_R{7`Z)EPo1{Z}&3Z7I!u|n>&x+nXi##a&K>GQe(MehiWxnua&h)GE33QQn4k0u*`TN?S#DOZJ8{}EVha=-Ag+!Bm2&M@HEH+0%*pzZsif87d4iI7^XMysiubWZDJ=hqKdSftBnPm0x`z$4ZDpH4XchJf85X6)=gaHd80q0<08_1Lb_e!*_ty>8jRW)$id`^M$eq8$(#%t=nSDV9&e>>*f@o<GfF5ZE2A?bTgo#T1A({}X3N}}H;$cL%9!P{ut`^JMZ><(im|X=s24-VVvEP3R`!-yaZ(^>h_t^OpMo{}G}URD3N##Qy&$CahN1^{qD{fh&$ggV?J)uRam}_?b;aDOwW-k#XbnU`X3^$dxb?Z$Gsvz5iuj{Fqv1rH#e_yGwgp8k^NJ8KLSHZ$3x+#)y;Ve*fHZ)z8<T*7?#OG+#5sfA6Qdr(Lr4KLXeDCk!(hpdXmL(np+L2KXVI(m4$ul!@SR}@z1r6I9@H9=|9`P{nW^J(ukykM)H6CK#v=nBC-E`f(i1sp)(`KkHe%MbAY+T3(*{9DwI=6$%Szc-cTyJ2^<Eh((54Drn<iw3m%mnnj@jT1i{g{l{;t!_NRTe?8inzXfV>GEy1B=~=@vpWhai4N)x6pW(oE%J0k*Pnzs8#D2!y08VUdv2pw;QCEb0V?I`cEh!``+aV6f#h>A~J()~l^*(w-|$Qg~N7ujSyD?ihxXExM|Jh%f<2Mc?E=4@rxWEzag0K?Dl|ch}mm<^?fpFK|~oZ{ni9sQ9j3ig*(Qnao!nIWeB75!Xlnfh$_}?UdSxp-!^E#`n}P1!7&JBjMIqZ(Y)#=_Q?mgD>cOS^ETRjo0(#>I-WVu>K(TdB-zNHl8ng8A-Jn>Egu2S_Xj}J%7UickE&UaV*GB7Y>HwGe+tThC4HCgZ2w^o4jmvy2(2S0#e!{r7tZFDVPgKL~XYYn=xrqX?@TtPwQ)UrTXdC=F}(D4yYinvZNGrK~`@$?g5}Ez`T(4aup<Tp<<|8dYWM-(~wvCDow>;cPNw9#w|?}tDH@f&&nQX#5Nh5_m)g<*<^1da-YrqN4D5xWEK0*49UITnz7i2Qo)H}Lw2fxsGt4f)h3^EA#9ULH?=2UHyNSM0h=5?@H~eCQtR*<6X$%f&`CH>vItJ!y5@mg=k)3)F$GVk3q`xqr=aK-PK8P33JS`t%&_3A!C_^Jr^&7VqmWPuPK(5h2p#TKQS9ZgsY`+os-6ZePN%qHY9Y!WRnE@l6sAcgWXAfiWvropr%^3{&-~$Vx=SDvR6wyNZby>~^8Wp0OSu)`_g?e^b%RsWhZ&0Cmzxd9=2KDpNF~EPAl)UIW-`Cysj0wzClr!{VR%lpiCFX&-+G=KC+(GgCW4j(jFo2r8xDtqf2cUvmqJ==<mY`}h+s0A-dzpKT*X@}=8?>STWP@;X8=rDF}<f-cmA_SfsTHsO6fN=0%rc;UV1e4-KFO)V33;COyb);hm`_H&LHI~TLVrCe^*uz*5929+KEJeIbYlsSD%`NGS1aDmck0|cy@K;45~y4T}%L93b9yaE(JLZz?E&NCu2Q?<p_A8KF=kaIRi9}1_@ynu9r?YnUDi6aE3Af=b;D55+FMBx#u~EVZuPZ&>Q2I5QG5Sp~q~_nE#8dGx@zv;yA)m+ctw|eEFdI(VsXn(8PIZx#27Vq7HZXh;hK6Il5z-=IyOtsy(El+n{&?UmgPwORpn}55RL^(D6siZ-95~?gY};kRQ5`0YEN1Cvbuh3mV9f?M@&A4f%5yQUD}aOE_Z0L<9N6KDprutkAF*pg=Io(|Sg@4|&5T&W-!@{t^$1a=o^ne!2vGz+)l>RijPEP+xfR-cz(Ll*ib?wQTIbin}#<nev<+STY*1ql(e#lm`bAsQMK|(Lfw{StOPV+1q2_g&M$V{h@3ep+f0F1hn;$3?~jAv=+>JmTpYzK&BnBsL@Zr`nrjTgQzi<poL?BQ`g4WAfUK3K!E|-i;ljCgCaC***2gU2jejeD{{DJyhxOd6YvD0`TyKmTfiDvVdk-}@)XR}`qELL2KcHx^lo)F_r~|mCrm%;N!r?Y<9k%$^}jy-Hr}vJl47@lcp;vLnLi|G+jpDi=M9v4!u~Xc#*0HLUeZrfjfBt*dB>Uwsng*CaO$(p&f$pJ*u$U1kd9(FKR{nClQUp4)=UDG&d%*b0n&Mc?OaPOlDHq|U3hH-U*-iS{X9rA34_^e<}{lt*j&Np$`E^JBf6`rY6NDevkBzi#ke(Nnxy8yG(|XUCr4~0TRJ6RD-E_SIFrFuqYBxZc*+J(K4H)TFMe4pR`8zxa=w~5FQ|hn%{w`0Q7Xqsl0*CqEaOWIzc`qiao{oKAVyu7=`T89m<|GvxRZyv3OKZ>_=<Ogn)QXMK&a9P#iwbR-`)CnYL?n5kcHA)<E!!rMx+^fF0fD!ClimAI^s8WwO+QSH=(-FVG4P;!q8-V$_sm^BMd|DfK`air@q`maKH&U#nOaO*E8JegW-W3YA5ON^WZrz=+%Z2u5gGGNQNPhaX~jb&DnuN*ia5(^`aGgGlg0QP9od>jK}^Z^iGcMJK?=~$P_ddH;w<#=}qJRaD-x4gt3fA?^i5^KI)&(`1^$yIlh1WhQBv(XiJ<Auq1$T*;HDGx|-7Eg}w->Z|RPQJI!P&dBK*tC@z5WcMQ&3&)lMbcsM=xUdZ4<6?exAx9K;D*K9od@vF+T(SJY-$#bg^rttZL;XR#Q2*`JjlKt_1h;7tRe`_!6rdb)=?huNIAswDQ!cRQ};Ta6)7dZL%IsPU?P)TM3HmKOnh91}{h1MBL6EI+q2-I0{Cxeh-k6riSpjFlsU_+}OL_D<t6|HZo=olI)G8z6S9=6TJH92BEb{+S1SM{OO3fwTGdiUOAZr--LeLdfw=sDMV&Ko`FTF*J?xh=p`v@aSNG55@wPili|LN~2#Z(iCS<JWH*&fH)$7nDW6okbG0*;h-CfuWbHPIDYY?Bi!G7j%NlfA;UD-o({!KZ3};7;AT&s#wTJ+c+cA0(HOf0jZO^FFazZ;GCrA6nohjUC<BoqUA8-4=0|kdjw2UZ6jEbuKNR<9W5yVF;lGmLO+0>v{x;Aa5gN!%l+QIACE7gylx9{U3`+Bio(+iqrY;AOLC&Pf@SV%1*ht1yTySt3WqVNCQI+M+l5+v1#Du436i;W@Oxbmpb5eFwILv3HtguKjM-^m9^(xM_vVE$gNiY;22B%<7;rS;DWpz$3+W5jFdSb+rn!p#yY>b+n3^2;w|&m_8+}g0<6G^{k$Bd<b<@|Q`r=)8Lw$RM^|e{$@<~#=tRhDHyuR~Tk~fUex1V@qZflm>Q+Hl_K@pM~>CsjD9>BAvk;V*Gx46{wtL};d0grTue#O}3ZO{G@=Lf#3lfteJ<mlv%E7B=}k0R0vh_^31gJ1xcWe04;jxmFiK87ci+F!AQ`U<TB(b#Yko`>D8A5cNvcD}gyaH)G|Aq%edcJsfDgzlJ7Rg?%@QDf-le;L*_sEry+xrsOUF9N^wbN"""
T=time.monotonic()
exec(zlib.decompress(base64.b85decode(setup)))
by4=defaultdict(list)
for a,b in rep:by4[a].append(b)
A=list(by4)
pid={q:{t:i for i,t in enumerate(Pats[q])} for q in (4,5)}
ix={q:np.array([[pid[q][norm(s+t)] for t in States[q]] for s in States[q]],dtype=np.int16)
    for q in (4,5)}
root={q:[States[q].index(t) for t in types] for q in (4,5)}
eye={q:pack(np.eye(len(States[q]),dtype=np.uint8)[root[q]]) for q in (4,5)}
@lru_cache(maxsize=256)
def mat(q,a):
    return pack(unpack([a],len(Pats[q]))[0][ix[q]])
def advance(f,a,q):
    b=mat(q,a)
    selected=np.unpackbits(f,axis=1,count=len(b),bitorder="little").astype(bool)
    return np.array([np.bitwise_or.reduce(b[s],axis=0,initial=0) for s in selected])
def hasloop(f,q):
    return bool(np.any(f & eye[q]))
def failpartners():
    tr=[pid[4][norm(t[4:]+t[:4])] for t in Pats[4]]
    cols=[integer(x) for x in pack(unpack(A,len(tr))[:,tr].T)]
    order=sorted(range(len(cols)),key=lambda i:-cols[i].bit_count())
    full=(1<<len(A))-1
    for i,a in enumerate(A):
        out=0
        for j in order:
            if a>>j&1:
                out|=cols[j]
                if out==full:break
        for j in bits(full^out):yield i,j
bad2=list(failpartners())
assert len(bad2)==30
def exceptional():
    for a,b in rep:
        if not a&DT[4]:yield ((a,b),)
    for i,j in bad2:
        for b in by4[A[i]]:
            for d in by4[A[j]]:yield ((A[i],b),(A[j],d))
def powercheck(w):
    # Seven initial *concrete* states, one per orbit, suffice by equivariance.
    # No renaming is allowed between steps. Simultaneous frontier repetition
    # at word boundaries proves periodicity of BOTH exact trace predicates.
    f={q:eye[q] for q in (4,5)}
    seen={};trace=[];n=0
    while True:
        k=(f[4].tobytes(),f[5].tobytes())
        if k in seen:return seen[k],n-seen[k],tuple(trace),None
        seen[k]=n
        for a,b in w:
            f[4]=advance(f[4],a,4);f[5]=advance(f[5],b,5)
        n+=1
        u,v=hasloop(f[4],4),hasloop(f[5],5)
        assert not u or v
        trace.append((u,v))
        if v and not u:return 0,0,tuple(trace),n

exceptions=Counter();periods=Counter();patterns=Counter();found=None
for w in exceptional():
    exceptions[len(w)]+=1
    pre,per,tr,k=powercheck(w)
    periods[(len(w),pre,per)]+=1
    patterns[(len(w),"".join("4" if u else "5" if v else "-" for u,v in tr))]+=1
    if k:
        found=tuple(rep[p] for p in w)*k
        break
print("Primitive lengths 1,2: exact nonloop base words",dict(exceptions),
      "paired frontier (base length,preperiod,period)",dict(periods),
      "trace strings",patterns.most_common(16),
      "gap",None if not found else list(map(detail,found)),
      "elapsed",round(time.monotonic()-T,1),flush=True)

# Form new, conservative transfer products for LONG mixed words. For a
# nonempty type block, each row has the same degree, and so does each column.
# The density of a product of two such blocks is >= either density. If their
# densities sum to >1, the product is the full block. Classify each block as
# nonempty, >1/2, or full (three nested flags, not three disjoint classes).
low=(1<<49)-1
au=unpack(A,len(Pats[4]))
flags=[0]*len(A)
for i,s in enumerate(types):
    for j,t in enumerate(types):
        cols=[k for k,u in enumerate(States[4]) if norm(u)==t]
        counts=au[:,ix[4][root[4][i],cols]].sum(axis=1)
        k=7*i+j
        for z,b in enumerate(counts):
            d=int(b)
            if d:flags[z]|=1<<k
            if 2*d>len(cols):flags[z]|=1<<(k+49)
            if d==len(cols):flags[z]|=1<<(k+98)
assert all(f&low==C[4][a] for f,a in zip(flags,A))
flag=dict(zip(A,flags))
grp={}
for a,b in rep:
    z=flag[a]
    grp[z]=grp.get(z,0)|C[5][b]
mins=[]
for z,u in sorted(grp.items(),key=lambda p:(p[0].bit_count(),p[0])):
    for x,v in mins:
        if x&z==x:
            u&=~v
            if not u:break
    if u:mins.append((z,u))
print("Density signatures",len(grp),"conditioned minimal signatures",len(mins),
      "numbers by step",[[sum((u>>(7*i+j))&1 for z,u in mins) for j in range(7)] for i in range(7)],
      "elapsed",round(time.monotonic()-T,1),flush=True)

# Count precise BASES not just powers for a tractable subalphabet: all
# cycles of arbitrary length from parents of order <=6. In the product
# semigroup discard a factor if its four-relation is a union of full type
# blocks. The already-verified cyclic type inclusion ensures that such a
# factor cannot occur in a five-feasible/four-infeasible word.
small=sorted({(a,b) for i,(a,b) in enumerate(zip(R[4],R[5]))
              if len(F[i%len(F)])<=6 and b})
print("Small paired alphabet",len(small),flush=True)
# Instead of keeping the costly full five product, use its type projection
# as a sound overapproximation for rejecting products. Recompute the exact
# five product along a word whenever the relaxation detects a possible gap.
@lru_cache(maxsize=16384)
def typeprod(a,b):
    rows=[(b>>(7*i))&127 for i in range(7)]
    r=0
    for k in bits(a):r|=rows[k%7]<<(7*(k//7))
    return r
@lru_cache(maxsize=16384)
def projection(buf):
    f=np.unpackbits(np.frombuffer(buf,np.uint8).reshape(7,-1),axis=1,bitorder="little")
    assert f.shape==(7,144)
    n=full=0
    for j,tt in enumerate(typecols):
        count=f[:,tt].sum(axis=1)
        for i in range(7):
            if count[i]:n|=1<<(7*i+j)
            if count[i]==len(tt):full|=1<<(7*i+j)
    return n,full
typecols=[[i for i,t in enumerate(States[4]) if norm(t)==u] for u in types]
diag=sum(1<<(8*i) for i in range(7))
sc=Counter()
Q=deque([(eye[4],diag,())])
seen=set()
abstractfail=[]
while Q and time.monotonic()-T<220 and len(seen)<150000:
    f,c,w=Q.popleft()
    for i,(a,b) in enumerate(small):
        d=typeprod(c,C[5][b])
        if not d:continue
        h=advance(f,a,4);raw=h.tobytes()
        n,full=projection(raw)
        if n==full:
            sc["saturated"]+=1
            continue
        key=(raw,d)
        if key in seen:continue
        seen.add(key)
        nw=w+(i,)
        if d&diag and not hasloop(h,4):
            # Two words can share this abstract key but differ at five.
            # Do NOT infer absence of all exact gaps from this check.
            g=eye[5]
            for j in nw:g=advance(g,small[j][1],5)
            if hasloop(g,5):
                found=tuple(rep[small[j]] for j in nw)
                print("SMALL EXACT HIT",list(map(detail,found)),flush=True)
                Q.clear();break
            sc["spurious type trace on representative"]+=1
            if len(abstractfail)<8:abstractfail.append(nw)
        sc["max depth"]=max(sc["max depth"],len(nw))
        Q.append((h,d,nw))
    if found:break
print("Small abstract semigroup: expanded/discovered/pending",len(seen)+1-len(Q),len(seen),len(Q),
      "statistics",dict(sc),"first unresolved class words",abstractfail,
      "elapsed",round(time.monotonic()-T,1),flush=True)
if found:
    print("Candidate for full graph certificate, pieces (adjacency masks; L0,L1,R0,R1):",
          list(map(detail,found)),flush=True)
```
