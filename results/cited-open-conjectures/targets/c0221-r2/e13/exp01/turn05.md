```python
import ast, base64, zlib, math, time
blob=r"""c-nPX3vb)D7XB+*hHa!oyLQra7j~F?w`3RXkn|Rq(-lyJfR^Z(wk&CS*hz}~_j?XWy=*5%ZJInh&+j}W^2>d)$kUCpsFJWu)3|WdCQI|uiSz0q6yZ`jqHy%WQmRtsJ<2fM%vB;vl_mvqvOJBdu(ZTs8pkr!M>Y9XS|z}OIgwn5DlQ|{P;W%JtjUniePVwk)h2sJMUw13$vGLZ5gWt5Q+l5i>M<!eAp_W;48I2WZGPz=Km@W-&x|B&O(*w>1Al7atT`V~oM$ED$blm|b#hr&d143_Y3?XTB~C7qM@bTITwkqEw|Hv!4isC1tcIIn)Y}@t#ZqLl0RExK_;@s8H~hS#M3RDm&AmMx;QVG!Xh)@uN(@^H4jJ^+>#10407@!$b41Pm=m?X~X(Fw+c2Yeq%YuAnvSw@aa>^=;CE022qHzHEJa|vvy*nF7cJ3jQS_!a#>?YjYdh*WPXMOXDJ>%UMm64nYN<Bkx))44p;h#?eN*$3z&dwhN7kuZB1N-w-|2#84iTr_|I&g32pX>b(0S5liu%gUC=1mU=7=oKgZ6Ki<8;*<%=@3GhwI;1f?gwU#oEG4{HQRQ*4)+x2u}sL#elQH&MiXQ+6j>&dh*+l>hoHS%BzvN?f3*vUI<93O1#5QWt6)Ij(*p;g9^UxEC}Ip5fsYRnLVyf_Te7W3G>4Ma(if0sYewpyz377tN1a=Wc>%uNb$n}dxGbs-DKAH@?m*KzycdaGdw|Yw0%QZSN9+&AL35#&?@wU&NZ3$%p)<mwKws~AC5<DlxfFda9g#pX0njI<N-Ei&iYO{LVAQ>VkAARLOq(pBj>%k<@(>++iCy?B9mJImVNr*WmEbg#1Ciq6iwlCMI|>Qimp4OBsAgZtA@aO~WJK<4=0WVKtJ&iQ9pGw4@$XGE%vA~Yo1K+0yEW)n9Y%3^x%zob+tOhU$EW|I;IXxQ=04G)o+x{wZCW7fz*cdQq^QcIuR;NBLPli9kO}-BK0G|i5_;9<;h}B-naEZ7Otu~1f#+Noq4{)aJfYZAKT=!TR--K@*CaTK{7k5v2sW<+`y2b6quRa*nEswyOemhnr;?Dh<_if1&Zm8u7zemdwa-8^%B-Ne#5k&OaH}x{f0*Nv|K_Vn;Qj7Tuo6t2N|&SG=s;m-DY)&wbsC`(pKKLx+Bh+B!HXrOtlBGapSUgOhODCWSU&v8-@t-ptMRQ93Qj(C5PStDOjKYyLW!x+aQFoM@tPky`ICapIzByJb^gebTv7Ui_QVy%E>Uk^*W1@eZP;>yH-Z>}gzMOHMcLuzHSN}JaJRn=2HXPgllLce?fR-&T_4LRvSpzG9xSxyWHCfE7p6IdZ?!goT^rM*Gr};9%R`9G*vv;bccYu}2FN`(W(YZqm4@AZdpbZ>ZvrtEWP7*j<2x4Ff^2lR39b>a^=1&#Q>~-+=3U_N(2b6@$J%puwdd~M^jzl>0WXYohc9*_D=e~Xc_jXrjdUFrrU3geb_UcV{uw*f`*XX0%FbZle;-iRx=vR)HrK|Rsn{mWDP_6Lq$v668#78ZCs`eqTj*X>=dWH5+tyXlp8x<6zZnfW4z8>r88nKvw`@Dnxve{a1+i+$D%wpP$Zj*yRLvmKa`~&~V!>SP^@m&bm$67~1Q<SJja3^~aAW4wxwG1CL`F8<%FSl9t$HKW?e1V`Xaf0_g)aJ8vnlr37)*RMnAii`9c@}fETH=B+L;$GeLRfdc@sgoR~sdVF%$>Vk1z#r{?W(j<XB;eRZ$WcG0ua%=Djq-0%qt(m_cv=o<Qqa0`$v1WyUPLG<FZ?&8?q-5-<(pVjP%38P})v=2;LNNy}0^77c)w20%-c^N}7Bn+J)^!%L_S!-a)0geGfeozEPxb^`(bo41b_HJnP3L%_H{)8ck0?(cS(X$H%>i$+iU`)p!S%Vz!RW_Zz8JFBaW8O+|dF*W=<wtq1JsR01f^3*Bw?zNuR*#k28vgbU2RVa0`H2T)#D-qas<~E1W5#bT*x*%;+23dUNe0HR`LUAu(D(suDABh1pWe(}@@xpb5Te|Mt)%tZN)}nxCc}K)CdHM;p{sO5!YR9fJ??^OWgo*LpJ43oZIU)grD?u+WAy5oY3?gI#bGJlWalgr(ADukiIq#ezt@2R90x*Q1yHrD4S33Bupv64O9MVZH7AjQ04R&Gr%qn~h5my_~IW0wO<1R{}Yv+oO_99=y&j6D3l6Y3|CLRZ~|ExHc%`GfUt=O+3UApx?SZ4)&qct7?;Ru}>DZ!im*Wmamx}h%9@Wi_E)(mTtRyTwKlVJ@SDu~Y$!2=q2_zX?y8^TPDn;hpmHhc#mW>Cvu<>{;dQ+wb@vZ2Ux@l22xi^}Ira@d17pPkYnbZ&fafv<FarNbFp84PU%VCaeb!4d!sD<0WDe1t`Z|5re2)jmRv*wPwVQI-Hc_#bsg1tBjoPYXhDUvqNFIogKE(<wTJ!FNw1a~nX;i$}9Y1EOdsN^;A{ik-X4TlTmp3SEheJyPJKhM;;~;(D&v|F{P&(>~|KQouMhsf**h80s<M!5&PTCf47-Pkv#}FZaohDhcB%lFmg@Mxg$1dAYY4tNFoZu98Q+2{)X4O|;z)rQ?2MxU<opiT<3!#24w6tCaa(t>|~uS1pJ>g<?XjRih~$R1H5DC+j#)Lz1vUy~uPy+%48z&B#q&4v&);IPY^2d}FEHno876pi!^65evD5mS7#2t}Zst&p+$a3$5gI<#|T!mJlzlFOumRk7{Xi{>>*S=Aoo3H}TfNPan?D&wiZ>e;x4o#pvI2Pj5`-)7Q88fphReEmC`H+uP_^7;(*UfH$TMJ2&IW3+}ktC2-EHmQKvwY}(CQ;l}|d_~{Yk`Qbh29=RwE_NdkWwZ8I-kUgfxoTCCvZTWawD<QRN=TkYAmzR9Z=DZa#cjtyTS}Wm+A8xj%YFi(7ltrBmW3DlwZLK3slEK=8^syAc6DUxh7aQ!Rd=ldlpq|Fy`?&T!82;UQpraJ-yJ~Co(jxsA&kK0m`Umpe><4@>o+{-diUPi#u2y=9<g4jCmtx(hVlV5j*De@)7+d608Wc?RQp=&!SF_)2+J&G~n^q_lM7`EoU%!&ax>e{m_a$>OQ7$3bnFGUcwotKT_<#WeZ72)dmsL`fI0l489@aJIF;3?qcB0s})14}p4U6GSq9~C+U#nb(Wtu<3^A!l}zH>ss+)5vQfo~FZdIG_dcPD7VFg&5d9XvrmZsE%jtwu}PYCFuUg!m_6c*0Hw|2xA^=n=V$aJBgI>FR_*5!>SoN9n<Sk)F_iLE#M7e3n<;H`ZV=56j`z_00`Aa;tt+P+KVarq1a{w@IhDh(Zquk5yU~ro-JHZzkqGzQMg6>TaipJ-u7M<S~r|NnA@~q|)YnQZ|HOz|)s0$&G~RsyTXy)mjo|uVg$Hn|UOhZxgUHeAuQcddSGPp~1}%yRju*bMVFxIzdKmDeEi1GT;awtGy1U{0S6`6@CIP>Hh(H&H`K"""
lib,csrc,wrap=ast.literal_eval(zlib.decompress(base64.b85decode(blob)).decode())
exec(lib);exec(wrap);install(csrc)

def targetcoords(L,idx,sg,d):
    S=np.zeros((len(idx),len(idx)),np.int32)
    for w in weights(sum(L),0):
        for p,a,b,_ in plans(w,0):
            s=sg[0]**a*sg[1]**b
            for T in tabs(L,w):
                for V,c in image(T,p):
                    S[idx[T],idx[V]]+=s*c
    C,_=piv(S,d)
    assert len(C)==d
    return C

def sparse(M):
    return [dict(zip((i:=np.flatnonzero(row)).tolist(),row[i].tolist())) for row in M]

def cancel(x,y,k):
    a,b=x[k],y[k]; g=math.gcd(a,b); a//=g; b//=g
    out={i:b*t for i,t in x.items()}
    for i,t in y.items():
        v=out.get(i,0)-a*t
        if v: out[i]=v
        else: out.pop(i,None)
    g=math.gcd(*out.values())
    if g>1: out={i:t//g for i,t in out.items()}
    return out

def solve(C,Y):
    # Simultaneously solve C X=Y by exact integer elimination.
    n=len(C); rows=sparse(np.hstack([C,Y])); active=set(range(n)); order=[]
    while active:
        h=min(active,key=lambda h:(sum(k<n for k in rows[h]),len(rows[h]),h))
        y=rows[h]; active.remove(h)
        k=min((k for k in y if k<n),key=lambda k:(sum(k in rows[t] for t in active),abs(y[k]),k))
        for t in active:
            if k in rows[t]: rows[t]=cancel(rows[t],y,k)
        order.append((h,k))
    for j in range(len(order)-1,-1,-1):
        h,k=order[j]; y=rows[h]
        for t,_ in order[:j]:
            if k in rows[t]: rows[t]=cancel(rows[t],y,k)
    D=math.lcm(*(rows[h][k] for h,k in order)); X=[{} for _ in C]
    for h,k in order:
        X[k]={i-n:t*(D//rows[h][k]) for i,t in rows[h].items() if i>=n}
    return D,X

def mv(M,v):
    return [sum(c*v[i] for i,c in row.items()) for row in M]

def formal(A,B,R):
    d=A.shape[1]; C,I=piv(A); C=C.tolist(); I=I.tolist()
    assert len(C)==R
    F=sorted(set(range(d))-set(C)); f=len(F)
    D,X=solve(A[np.ix_(I,C)],np.hstack([-B[I],-A[np.ix_(I,F)]]))
    H=[{} for _ in range(d)]; Z=[[0]*d for _ in F]
    for k,j in enumerate(C):
        H[j]={i:t for i,t in X[k].items() if i<d}
        for z in range(f): Z[z][j]=X[k].get(d+z,0)
    for z,j in enumerate(F): Z[z][j]=D
    A=sparse(A);B=sparse(B)
    # H=D*T. Construct the exact rational T-invariant span of the classical
    # nullspace. A*T=-B on that span gives the rational lift (Id-q*T)^(-1).
    basis={}; queue=[]
    def add(v):
        while True:
            k=next((i for i,t in enumerate(v) if t),None)
            if k is None: return
            g=math.gcd(*v)
            if g>1: v=[t//g for t in v]
            if k not in basis:
                basis[k]=v;queue.append(v);return
            w=basis[k]; a,b=v[k],w[k];g=math.gcd(a,b); a//=g;b//=g
            v=[b*x-a*y for x,y in zip(v,w)]
    for z in Z:
        assert not any(mv(A,z))
        add(z)
    assert len(basis)==f
    for v in queue:
        u=mv(H,v)
        assert all(x==-D*y for x,y in zip(mv(A,u),mv(B,v))), "failed rational lift"
        add(u)
    return len(basis),D

cases=[((13,2,1),0,118),((13,2,1),1,107),((12,3,1),0,189),
       ((12,3,1),1,174),((12,2,2),1,67),((11,4,1),1,214),
       ((16,2,1),0,257),((16,2,1),1,241),((15,3,1),1,407)]
start=time.monotonic()
for L,i,R in cases:
    idx,dims=setup(L); d=dims[i]; sg=signs[i]; E=entries(L,idx,1)
    C=targetcoords(L,idx,sg,d)
    A=matrix(E,len(idx),sg)[:,C]; B=matrix(E,len(idx),sg,1)[:,C]-A
    h,D=formal(A,B,R)
    print(L,sg,"target",d,"Q and Q(q) ranks",R,"kernel",d-R,
          "invariant span",h,"T denominator",D,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    clear()
```
