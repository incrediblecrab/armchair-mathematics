```python
import base64, zlib
packed = r"""c-n<n-ILn76@TZia9$QU2nKeud4SbUleC?=FP%H>ZC+fL5w-w<EjyNo*}d8R?L9}bjcrV_GmC9W=XXAIzNFE%$Wl)lQJ5@Cv?tR%D~uOq=|(DUWTv#owfBX3xhT?;aYOJ`Wbr97BTK$Lsi;Gq6sL8>qrGtRQI;eka$wbpFWE@}Q#ZfodY{NmJ*W5l{_&%m%3m}$Go2;hMbQxd%YL>OY%>rp;q`*w{`xzJ(_RqqB5ruY``=VVz2E-G3{T`MU{zB_reZYu$_lP_f-D~W(FO#KH6vtB7xbe~;rT!x?DLV%;kkhEd;7eHZ+{evt(Wt{NUJYVbT1hIEk_>w$*rd{<Ef?hB1IB=#J9sBzIXJb@*Lk(Dof`B<aAMy*6VUy*Jdz1(xcx19;rXcM_|HSXcpvyBp?n-k_bg||9KIP{?cq1`A4RNQ$mU8NL0nW)a*}C*?+H4Q+T{Jf*V9f^?QN>yta&;s}QG~@@XM*!3{I5^_6Y(DJ4kezhi1@mf$$bNOcmOb%?#`AiuA$<H^Fe(=pCkpdJsa3PU!8+=Hd8E}MzfjKtGTMNT&e@G5gF4c!0^CBA<RrDr^j?S7TPVHr-!V0j2F#^JJ^%CATZVNQkeG<cebNvWNk%dChsY=n~(M+y-UNfWU(G)rQt#kZCkU?$0!+q)|RqH`gg$5reto*0nMA`CS$_n+9u+Dl-#L+J$T>|TlTTNlU!8TL3CR#ve0eqRLhYy|)aBCQxm&lvnp7oi;}pFk@gSG2{Ol+Ek&#~WMkq_<&hZ8TX}D@_e8(MprDW9LL_@H$vGhd3g32c5-jbP!!BrG-#zzVZ~rOW1g|ME$>Z%#I76pXJ?RKsrEZ-pjpAgx!h@MMn)B{=pVcPZGFJ*kT1cs=-PZH1MlD7b*tdX=`Loc>;nv{{hD=1g1s7{wPiYbc+(MwfC88aq*?~S}JMQYobN6rEQnNfmzP--T)*{wqq`X62ChcDYmVR)C}?>VliX~Ne}*VH<K~(TNb<o!&mFN@7Uq3p%?7Ww~p5V1}^<VzIM_H{&BitaR3WK8V3g|!<82?VF%!W1I#h+CX1Ok8#E*d0Dwjz4W^t<H`UXAZ}8cQ?n)4PtVMaa7KPTlDL#()0D|xqZ_Bgc9??zBm+~vlJ;&=HRi$etzMXiYN#JA{uyF`3|K07SKLfuwX`y?YshMu?C1NO>ReQ?XT%-M!r)w!(VA<TpAq4pZGTbBpO@<WN)~+1j?xCB9?S%>7L22191E<B_7Ly11fj;_gzqCss5`ISNmfKkb3;T9eHZF5Z`y1@TS~?2_-#6W7>Q+32)V+KNaS!YFYVa`(du0OI@}jV61@X{!9o{hsP|m4`<_2n54w2uEoi?`vJtMtPr&JW&z#bLF00jO;r(y_Ype0#QEOL+Z03~*^xB-WMuM9wg<6tm$a-b0@3#PB(gaoJ!kc6o5(G_;_-4lrxUJ%}fXgmwCCc*h9OA+{avFuSezEGBKP+BX4I-{GM9mM?*K;PdQlG@X#rQNq_Aryj^E3c8<HK35~8ibwh23m_tM~aB&fQQYF36}fmedu5MwF<SfzLaL)>WLxDjb?S6(32%$DL)eg_NmG8wTxk(;l;;8f;7tkOH~0Rp$AvnCKatbOUGc?;rztLQ&?2&b<nWBWo}NRx^LTQYL~X`j+wVYirNS^8HzKjjwGaO+*S<S)5o6U+q@*}GI1OT3)_CX{=0R4B2wN6A#hZ#UI=t}hju|km87J34h`*KXVheC&H{pI_E7Ei6+rk)zSx)nJ!7(s!1*s&>zrw5;qsRoQQyH@!gA~j4}(jg6{~u*+`lER(g8&7(}U-Z8qf~;&#o)By=OI4cgnW$RQicQ2ju-!jh4f-(sd(v=&ve=fs6&cThnMoC*yjoQg^#`6re;&dR<`2N*&C@fkxa5f@$4aSrNi^Lj{nfZK>zIVo};nTU-!#tZC_*u}{|-<|`zZ&qKqPKwu!zCtymapMeSeiF5<4NITN{9fv(;l)c3DS``npbiEs|*JV{w-Ys<HKv1D$Ki#*}z$+!6=w~1L73@VWu$Aq%lK|L;&A!GW%3|TRHifsO#U#(bQH3FAD~~O^b_sGlKhLkQZ8C<w|1e-C>!BUH+N_c3b~hc`^Goy+!7-r78czeo7`W1V#D>HD3ciCySUD$Br|n8^7j^n;!)3ydC=Gk37@X-Eb;EG%Zi>Gv{F$;%XMs8!hOz~l*#=G?;Ql+aCq4x0-T%^V1h|9Jd7y5b84TY|;b#T^Q+BpGr9aN$4|cYzQ&wp^UDP(vl@526nPo3*tW+|*TlnqE7$jU)8-%wXcJ9Ckj^9o3*Y7D(9UH%~pmJ`f$l;<!`d>WWU6R{@DX4>_FA#C^!V%HGBb9W|&j-Jju;Nqu?xA~)Aif35C75;O?hNvTzmP~lTajhk`ZhuCgf`6Gs6jyS7>wjjs<zs@n>3<$D%d!^zaP_0mKkjdp09BMi<B+x(Xn^8BbBIbV6yGiEd<WawBd!(2tvlOH@;CkB4!U0DTnf;40V(_bRKwEU%_!!;B6$Nu$({!op(<rZWi}2I?h0pobPPEt6~3hTWF!fY{e#=@*qkm86(L*|NZ-zqCG6rZgv4Um|44Kg+$J7cu;rtoSpI*84;wMjQ^v?{!A#FCVYSBN+zoP%kry0_Tuc`TJ`dlN|oHH)LN<?7O-t1BjXgfkaxw~jOQrYs>K^lYXjWTe@r2HLN-vn=;jpfgkg(0{LyGHqNBTDaQhr7wt-e|0zXjkN^Io}!+X<Nnt|Mzl2N75wTJCK3^*9Y=h}J_v)ru5>8zD^;A4h5ubpVbJz!g~QGhvnKfF$4D)D0EVh^OT3wRWr(lxlG(O}DQZ9hG}<U1z-E(T~P4zbsyRwkRBIbLXL@9!K>CiZyJ<O>^@5WrxYx?ogDwjh9CxE9L-pf!8+@wE-7#?FBC<W`E9^&=bs?HfX(#~@e_w%&RL?J(#}3+&-ZZ14u#y<c;ky6KuPMYTr%2dmuETL"""
exec(zlib.decompress(base64.b85decode(packed)).decode())

weight=(16,16,8,3,2,0,0)
def validate(rows):
    inc=[sum(((rows[j]>>i)&1)<<j for j in V) for i in V]
    classes=set()
    for i in V:
        assert not (rows[i]&inc[i]) and not (rows[i]>>i&1)
        classes.add(((1<<15)-1) ^ (rows[i]|inc[i]))
    assert len(classes)==5 and all(c.bit_count()==3 for c in classes)
    assert sum(c.bit_count() for c in classes)==15 and sum(classes)==(1<<15)-1
    ms=[min(x.bit_count(),y.bit_count()) for x,y in zip(rows,inc)]
    score=sum(weight[m] for m in ms)
    assert score<16
    return sorted(classes),ms,score

import json
records=[]
started=time.monotonic()
for p in shapes:
    b=Base(p); ws=words(p)
    todo=[(0,len(ws))]
    part=[]; added=[]
    while todo:
        lo,hi=todo.pop()
        if time.monotonic()-started>268:
            print("RESUME",p,lo,hi,todo,"completed shapes",[z[0] for z in records],flush=True)
            raise SystemExit
        ans,n,t,rt,cert,rows=trial(b,ws[lo:hi],60000 if hi-lo>1 else 300000)
        if ans is False:
            part.append((lo,hi,*cert))
        elif ans is None:
            if hi-lo==1:
                print("unresolved singleton",p,lo,n,flush=True)
                raise SystemExit
            mid=(lo+hi)//2
            todo.extend(((mid,hi),(lo,mid)))
        else:
            c,ms,score=validate(rows)
            cy=cycle(rows)
            if cy is None:
                print("LOCAL COUNTEREXAMPLE:",rows,"class masks:",c,"semidegrees:",ms,"weight:",score,
                      "full-mask closing endpoints: 0",flush=True)
                raise SystemExit
            assert len(set(cy))==15 and all(rows[cy[i-1]]>>cy[i]&1 for i in V)
            b.cn.append([-b.arc[cy[i-1],cy[i]] for i in V])
            added.append(cy)
            print("required additional Hamilton-cycle exclusion",p,cy,flush=True)
            todo.append((lo,hi))
    assert sorted(x for lo,hi,_,_ in part for x in range(lo,hi))==list(range(len(ws)))
    records.append((p,len(ws),part,added))
    print("CLOSED",p,"words",len(ws),"replayed proofs",len(part),"RUP additions",sum(x[2] for x in part),
          "proofs",part,"extra cycles",len(added),flush=True)
print("TOTAL shapes, words, proofs, additions, extra cycles:",
      len(records),sum(x[1] for x in records),sum(len(x[2]) for x in records),
      sum(y[2] for x in records for y in x[2]),sum(len(x[3]) for x in records))
print("records SHA256",sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest())
```
