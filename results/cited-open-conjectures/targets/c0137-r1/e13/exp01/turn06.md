```python
import base64, zlib, time, subprocess
from collections import Counter

# Restore the GMP-backed finite-field factorizer and norm sieve from turn 5.
backend = r"""c-oaZX>;4ia^LkUuuNGG0}d&Ivg2n$qhvRJsm%vDvc0KI6_=$N93&y)GA>(|_21Loa}c29q_SR<gPESbPtZ|SiNF0-{8L&)Sr;eHmCSZ!owob@dbk_Orb+5{yqC*%Ki+BDI4z%V72}JwEaGyEzfYpJtVdhByqY8Wu1SlXQ^-7NDj6jXAPmgztxy-Qx}r&UMG{}b5s-7@Wama@(X`I(xnz%Z(sp&>z=<p8P5M1?8JqdR(_ckjrm@r3Y3>r>*L|8L7Uul?7da1QbO3NUugdC9J>W${5s>z-eE<|nQ?7jVkp*_Y6@IWSYZrM-#K+k(NP^@-EV&fYL(p{VCg(nDMT?JtX1GO4w@zLb?k(a5D9iuj06FqtIVD1}Ys>R!C0QgQuLX=x8l}`IyX>eSZdM_C{0r2CRFb@EA6)k1M`)HzV|aW5B|EoHWO<o}dNK1^pb+F~VUM{vW>?GCM8QE8aqq5mQn3iqD+3#((<v%LuG0-0K-~k>{gpu!+yhj!PN(;qsX$OKT;Fey^iz^G36aot=s@NF{Q9o_2}jIxKLXe4^Xk9;<HH}9%e$Lj|C{7+^6ER#?sy;IDlO8sap8#<U6xgC&D3^Yl}LzN>@%Og<_q{E=do-h+61wISm#m*&@x^_3v?X*s6*m=fUdVZ9?^vs-4H=f{^&SbQwKUsz7dv4-{9wmBO0Knm2<cfk<kQQi?T%4Co-Z|;ji_oeigC)mG~G?*hI`YYXp$wTXmA7yB@uY-+EuVvK0m;IT=JkAuvuQ<2fxt%U6Ca7RHnCCc}@}HJpOSySe=4E_gA^r#|BruDHsX^>Nrb253+55!(3B!XO9t0?-8a*XUidnet70F#^}RpXQraAHB4P5HifTBn<<P6Ol1&#0*O1&pA1=)Gi9%6*2J9bYrwB=XFAg&j<0^L%bd}E3Iaw(d;fJ#ojt9P*t|FzWfL=DNy-&*(a!0RH&c_ScPf@_A;pe(~1UVhC-b7)ys+D*6EFTkcQ+TKku1M4u;oW<(H-l$38#|AEgEpz7UMTv%C-v^8!Y?pwuw^I74l+S3lEL)7D+oIyYtfNXcr;(>@@dLkqw*aJSvE)mCW$mJA>s{U=_y=!@_?%p%40;{1H8JxB;hbGJ_CZs&EF>>#f&4$Gv7O{5!NI6&GzTou8=6HA4U{5}(yjF#Sk7l;Vz$K2qtt7*n~D=@};V2lN=QC+4;9OE%vwJb#!OGzE;1?UJrr%QYW??)tQ&s$Jpe}d&nyCViI`4%IC5vxjoam_3+2q0@LMxo}==JNHAAH~(>(i{yvaceW+;kwY8xOMg^RxK@W0ohWkaGwffhc53^*sy+6O!uixScD}is|NtG3WOzL;RDR<)JZIM$&Pv;C14%3Mm;X42L%U_CqROW<-ed(0UT|!GV5DVvt{JCgv;u7Xv8=mCw)>k7`^5~Xv7c6Vj(I`yPt^yA>>H<qh44r&OgQfD`2z_0NM7%;8#vDR30!08GxzMbL&*)*Q6d?r9NlqOI!Ds#5NHA6L@_sWT5!H^k;W>VV7oYT0jN*Zrdq0(Q>Lpmtuyl1#ww(s7%;2U0<irH`!fzOmDRo4BHi*4*spoE96Hp3R&R%CeR(^?X?riCT)nP171a7_XwF=eaNiZOSZa!+|B9EBjyd-ec}hoZI`G4xA}s#Y+f+WpTA-3*!n2BmtZGxAVU$FdDS(0)neYvNglPWvW_Ca*wI|Fs<MY+o2xvuAElr$E2D$1vloYe9<kif!jwFx7n)+PBw8OfEU?Mq21Ga}9aT569XmMZ=Zb)LnBHG$D%6}QwBuT8Avb8bUn2AmFnN~*N(Rbip->E{cFuXBRUDOs9(@~HTvJ<hC_955xMz{Asr?|_ZNWOa$<Y_et_||mfA{Y4ty32}*Z=z)fB6<~)5MU(TbGIo&Kjm^R&_%N*nsN;YpN1sYb3=CxRi4Pn-sS}V2me~vd1lfKn{kXi)rX)u7XZ->Rm6Eko!a!j9ttJeZ{1xy|J*lx91<JLr`>g0(y%r$FjZW;LgXE6{XrStbb~CWy&M!fZByE-!UGu05?cf^*9jriE1)wuBo!rBpIvj^R`YBXlr()(4veJT4W`CK?xXW7&x%yCm3xny{xqJmjQ*#!3);djjaJlvQi-M`2H*0U5rHoBBQIoVV=eU5I}JPJAid0YIDa?sx?aEEjOTRLE743j)Hqi5hS>&k_r?Ea6rg{Q;5(&Onn4^PZaK`+Ff0Cm3yMpmletf8PMjnT`G%~pPD9=;e*QOh4pl!D=XkepywzAcwr5|v#i|wADV(q#Wb-x5})7jBRY<>gJ+-vJ-h%8$Orss?;o0EXrHOS8LDzCQG5(>JFGMU6Z_vOvHSD49wm1j3*bz{G7>&KJ}$Wbgk_Gn3Y7989BtQ*&Z;t|X*F#|(1C||Y~A<S<2b5CqYDQB4eN#qZrav$<0EiKT!_K08X0Nmw7EvE5P(V0)u=&Imj|1)p=&>tNhqjLD{qwPo6WFjKbO<d&LqGMni(38+F{t?3Jg-&K%HnL_q7K-9yk<CeACyu77g6NN2mFj6AaQD85}J=$ZMcjVbj>Nn1guN$hEj=M!-Dv5eEu)tz`@AL>@F}q%hRUT-9i$Fm(vmE<JSzG8Sh0<4x0!+hPLj{iKwTuTn%w>>lk%ZCb`AlEv1Yyox9Myf7mROv#|ZVRhNE6Zmd|V;#ZcoGfri+~VCB+-lTjk{7Bz6VBG@%-@I<X5}rEVpFT&fDMy08Ugo6?^V|}?&Q<NwxSDCv5q|=8toJ4Ua(;tzJZV{Pzrlghx8^3SD04~h=X;rs)13G$(i6=5=C#K45`IdIK);f^lxWp>ivt;rg_4h7RK8xxG~3pwyMi0X_~WbUFJ?D+kKXXjt0MlM|H663gExY8grD@-CZPskUGb=rsilD#oPh3v7uUYdG!FiIYni*ng_krRA*ny`XCHX^FI=VkoCj+w5D)@IsEKTfvmU)Imef#?9Bc1VzQk_(S*&v)@cikRPqf3uPS!-ua-CWLs<Z9oNS#iEdVD>h^sT~zv856#h(|@LBkg9991!|yTV;hcGKyEPiFsliJ!TwqrE6(oAwDlH*GAU>C}Ha;oHgV{YUYbJxw^GvwQ(mw#zGoF4YkdWgD)n^GDq!in8_-Jbjt>3P#F8GoEgp0{nQTFRdZf_!~O;KvQi~&D*j~6Id2FV+zO&Q<$5*4`;gXbnxvi7_35%=Kv3RB5lgL!3&BA{+D+G&hj!$J2<(xh?zYC9^e$1usa6zJ)*8<u><yb47@=Px02BI&hV|%EZ*1~Nv5&P{&zGn|1i}!rb8TN&Lah(1aU&SP9dwscD>pJUj$07-mGN_hWre_b_`GwT$|K+Bi1go4vZ+n0%<4UvPmslOqD2Zv^g8|rsmw(RZJq%FKnp2FZdo!ih6xNRTO9bW~e{;Txd<2SX$Nejt#WtMMH7XC+K?d;MR;Po%4lM0REL$ZlziHEY@-w5?UB&5$$(81wXoc<5i5)>K(4|UeqdYG=78}f5x8@B5<Rm7E35p6{grM&Ba^oNh;MiOYejC;R>VOb(j2-zu|AW4?cOxeOSEX%S*m|$CS2z<-ZBVgW*8!OW-l&G8Ar6&7o84%M9uPz5^x+V1W|2?yvk;#@*leZ}17Ym_`e6S<SyEb=kOzVd$OW_Mu8}pI($RYdw4i3`HSJ6h=ka2YkqYq?JTg_;P4XWga>9jE;?MNLB@kGLGl6g@Hqcjazx?6!(sP(la(wY%;}(C%s;KV||naRQ+5GC_ig|wGn%8Yb(;>7%V<{`5ssYzyk!#etlT24x4$?<*uROi2*}M<*1z+Q9;y0jX@z10y<ZML5%fkRfA6w6R>-60h->->0K2Y`UEyUZOvdH*S?GOJr?WD%P9!h*=DjW$^u1qwTv*JAX%&89l6dR3sEQLxL;O6hyP~?e~4BnGi6JWvidB(1e!YbEchlW9&!3vh|lZQ3W5_tD#ps?dY`dR7zW*Eu5nPHwY7|(gXE@?>;;)s;?G1E7faf!AU`NA*Yd$#LsLF9<Rx^1QCANDpsjueqS!2&qf6{h90KtG0KOWP>;2|c_OeUtM`}bbUGJv{0AJzd)d6fMT)UjQ=9qcFB-2>+)x*_(?DR$Q?a1I^x_rhU0FXHW7p=h?A<WfchI$%OFuLQY9{9@vaFp$f2C7?@Hm$2Fqj_g<j3Gf2koVJGz{KE&P#rh;3sJ_-UMMZvZ1@$@?@_a%qSWss>JZT2k0m2jL@#CVew-pgEL@n#>2)P0^vJUU6R#Hk+0msX`64>8L;+UxBdyDxm%Tb^M$-4%ZxtGa`g%}ab6yDJtK3iyYH`%!P(Wm$Hhspzp7f&k+?h{JfLFX)sv_hw@2GLe7o=6laM{qjKtqJQ9tzUyYl{s(at3!0eW*|`NY<psR}TYG7uKZFs3JoP&<nTq`e|fn8(M^@tf5tJY^98wpXQ}uYgB=644WenL#!Ju#YPM9P=CsVSY|HYa42<T)%@C5-*5%LfktshEJ3EtA@dCSx16ow<|J>KUa?WR2wFz>6R&v2<A!5%k0XR)^LL>#)hEzdpzQuTXqV2ui_>lw+f&;jLywvkFjolNE!cGOS23ARoXPyYO!0@x%7p{|J7YYO74VbX0a=8{E`nntu2+g7VHh(F?Dx46BP!!$Rm&7K_o*uo>K}Ctv(EQ9wAV>p4=%t4j*Lw!>$drt!YqIz)@sleDH}Ed%+-P$xRfQVDd%bghL(Zs+)ztovEo^l77$J#(;;~fnasmjI=hvtx;LyWI%u(!e!`zKXaU7zxnVQ4_UU0*U#Mk(9K2N4566#q%XEjt)(+3N4Y)y}Y7020vZAVeV9KML#*OZT%dgnN8bq8T1<E$GGWc%*JbS`CI+`sh!uT+KL4OBfi1}oX#SWnMhyeay8k&2gxo@-rHK#gqGPx5=k_~@8aj@%z1{F~%77kwLLHguwrivus6e80?AMn?H?%h!ogDlqSltOUhdbxOJX_;l^S8OUCeJ-Cke1=aj=)gCUT~antN>eH2>AB*f5}dA~5yAB-(`%$KH#J?|izaDx+QndlOaLB~@&m8O^)$V*oQ`XPz5!($?~IOi0^#xX{s3sY!#vn_75-}-FN7?3(!kezhsD%1zIKjUTpg~8F>NIr{$Q$$!f3wY%21<Xr3hFRjM16a!Q`}XMelc>!DzDg*h!oa#tgYay<&&#9+U`5di?hr5EjfE8DW_4@E%7$<BEcsc_Il$Zg|+myTs%@N)eQDV0Z;?%OZ_j7R2B<km&<VrfIPoCjANps+y5aPw&qN?X{vbdvhZFC(|JcGlm6FS8SyTqA~|u0-ZOYVEK0m${39onMw_B`Rli8hFbV1CdiU)D>MV{%lxs^fdubdy?((~ZT+wUEsg32w(WQU5`@24uradaTa;Ao@GZ$7Dy#qFTb0&H{M=pWMU^|z$$vsrwprKg)vy_u-^osSZn1@@_WebO_t2>5$Zd^c-%~?IYjar@WVLtxp0xf$gl8`>*rW-*(?Rwo+KdxpPd-tkCYmHZBgP5k7qw<XsZNE#aM6rm#z!`uYYKhS)Oqlhv9$n6WuguNSK5P*7tRL4L{N3oZHgiwFrR2>M*<7*+2VV)7LWA-Cj)`NAYc3wx5BY_DC7SCjw0Xz"""
exec(zlib.decompress(base64.b85decode(backend)).decode())

# Identify the last surviving subset in the p=251 certificate.
from itertools import combinations
rows = [(3,10,7,2,8),(4,10,13,13,15),(15,12,3,15,13),
        (38,3,16,15,1),(81,7,9,2,13),(89,9,16,4,4),
        (235,12,4,9,16),(245,3,3,15,2),(2290,3,3,1,15)]
for k in range(1,len(rows)):
    for I in combinations(rows,k):
        vals = [prod(r[j] for r in I)%17 for j in range(1,5)]
        if vals[0] in (1,2) and vals[1] in (1,2) and vals[2] in (1,16):
            print("p=251 last subset before d=10:",[r[0] for r in I],vals,flush=True)
            assert vals[3] not in (1,16)

deadline = time.monotonic()+282
certified, pending, removals = [], [], {}
try:
    for p in sp.primerange(607,998):
        if time.monotonic()+6 >= deadline:
            break
        R,removed = strip(p)
        if removed:
            removals[p] = removed
        ds = orders(p)
        common = None
        no_mirror = False
        for ell in (101,17,47):
            left = deadline-time.monotonic()
            if left < 5:
                break
            try:
                ans = test(R,p,ell,ds,min(80,left-3))
            except subprocess.TimeoutExpired:
                print("timeout",p,ell,flush=True)
                continue
            if ans is None:
                print("unsuitable reduction",p,ell,flush=True)
                continue
            degrees,flag,counts = ans
            common = degrees if common is None else common & degrees
            no_mirror |= flag
            print("p,ell,subset counts,common degrees remaining:",p,ell,counts,len(common),flush=True)
            if not common and no_mirror:
                certified.append(p)
                break
        if p not in certified:
            pending.append(p)
    print("CERTIFIED",certified,"PENDING among attempted",pending,
          "nonempty removals",removals,flush=True)
finally:
    work.cleanup()
```
