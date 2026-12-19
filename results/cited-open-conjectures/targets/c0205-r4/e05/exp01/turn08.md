```python
import base64, hashlib, struct, time, zlib
from functools import lru_cache
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Reconstitute the orbit and individual-cut enumerator printed in turn 5.
packed=r"""c-oCRX>a2?lHdI+oGjoGBid`(>B}<R+plLEctFsT^t^9|66l~~CbFdHaO52Cw{KOElI1wPm;kZJVzF2k>yX`B<>{s$rg1F8Ql&}JSDP%&%l`MYN=ljYek50Z6_=3;%N`-Gsw6DaG;UEtKU_<_reMp#T9&6#6_y;1*aRx^=?sm#@ym6Cw(@~wuKbwO4vmljLac%Y=Mtv9=E!oF$)fKU{qMYAQ~_)XWl_L*U6l%`lyZ};R4khfi7X$}{JzF5N!<f{TrI@X8uN@hlVQeVzGnSZn)kE5O8VA0|G+<LK#YLgPj00(<r(Ys+do`g?^ltI9RoS$*-Oho3VcG-UYVAD4CguH4}ALJ6Q7(<=zse8oS%RE%%{%B_KE+_<b!kW^@=Lrs;v~uPoDt%nNKEP;2+SYU-<bsJjYW${i2@}Ap7OZbmH~?N1Fsp2gZSO(_3rf=l5(ztOH1NtZEgq)H0zo2?@V+re0sI`nanv<3ct9a%aj6nP$hW-jUQJ(0RGLxy}7-Z8?kxBtkfv0IVlzqKb5r=Gj_>H)SqmVI^I1#GOn8;KBoZ$+~3+i-E#5KfVQLDc74~6sXM4OK`gp_;7lJkNmA-mF-P5d2<{cDW12pKrOf4H6i1!EpEAeJ;L=xQEjYRh%uqnh!&2veq4btj2+<zA{qKe&_=a>67?;g2kb;xANeQNM+>B7cX9C%fx+T4n}umos-%)f<j~N$46TZTHb8Oj$cTTrEUO&YT~;11t1OmQ0e3@27Vh2highFh9OQC)A`D6P?x|T-TELiJE<p-!<VTUUQHde=GfiZNCYbacD(ECe;u%qMe=8<ZQv42SnYdytw;i4vS|M1{<3~#b{*7v2`HuFI?8<u|i<|{kdAPju1YF+VVv!{O0gW+tdR^1_W%u%~3Um(MTwEjG{mfun7UK+|<U&F~EE_X@+sxr<RSLM?*8YB5pg_jUf(&9}!w-l|l8xXNZNP{3q61|$7d|=S-CP7T@a<rzhIb2bKXhhCmo1kYq>PLY6%U4Y9MIm;IWRV=vdAx`WtE)SxDWS}0gyW_DuNL@7cg3mJ=Rs$feQmcaITK-e6T=s5zGd38Vlj~?CflF)+QZmqrLQ=6Z0nZS>@94TCE(=&eO-j${}$)K+e!d_z47euT}Gkf+ESbm&>r)sQs_Jl57dr-eY9NT$>JbhlC-Qth=#MMQ{M-S4#)7j4|Gw^2~l{KuZTW?+m?`3UDq!k7v%L_cnOEjT#{j*P=WCRU(mfX#p$C&^wN_B}o~skIlUmbVB*g_2+j2;?|Zl5DrYTplEa)dy4|fi@rJ$cSma=7+k6s;mqfUi^lfVLCzvZS2HbkyHb>*b&>LY7by>2WYzJHhRS2f!C6J5wi}?er;xD@xd+CJ&dEly#^v#zQJR7LR^Ehon8o(_24scXzTWRnijkjXGKnk;*7#!+t&Qxk-YfD@<fo^nz5h~47*~<(&)YP*=m0~_$^ob-bCuk7K}ofdxeB|WW27oc^GN10y4m<ycVR104U1k?z>a?6Z)B1Ap#=R$t^r;MjWkzDxo~@s5(>0g+5aKV$6r41pJICM_7DI`03S7bHqzeQ1eJ;*gWP0krgdjkNuh2N8L^tVue43ozugv=Pj7dCaFA{KKjQT9xkr4gqvcPJ$8w7gRpMvh$MAT5<z>43;7lOGXZo4c<|)P4?GY7=JwpK+TkD9gBl{<ZAPL9xx2b{%3rQ4@s5pLZ=`&<-u5lA9k@jRRfMkC#=!Xk2W<a$MrzX-9TNjSSLFmG{H~>~F&!tbezqZ{$t{UWV2YE}#+ZMUuD>!B=PU*2$UH0O1E&$@9J}Pf0;*^G4&&HuzS!=b3Q-)%~#pi1^gqc1EiDgx>?i{ot(y*%%Vmf8US}PO+E(9SCqyP(mj1qL=N+=PR(qpg%gp=N2fK~#5rRNEO<I1xgqDtpQf=(m^j>XH0(>}(K*N8pSY$zhsmArO9jL0=?L};}BtC@|p5CJqm{q)|_j3?N9$cQZ8a;#vg=F^F*Y#SLx{U~oSX3waV>4Yn;LCnR?w$L*=O-IOf(|k;tRL~OeVY3O)9@o&|Sh!n@O6~^Iqt6<LLrxwl@LBOZoxJiyI4-IOItb0}8+H@owt-1>71*u3H+nav%CYi+)8~#U92+Nw0z4Ai_5`hIF@XeeGsTUK*|AcA0x{dQH%FBu?t#1=vw|)OhPFJ3SddHqo^*-^?HUhmxFq|%>bQbAIOdo9ivQy4bcy$Ot#0VK%IWcqKL4Q4tX@J~`sne8ogQc+RiX?$s<In1-1yBPFawC(1-4vEJjCr?^mj$GE#2S(_oKVz<Q!s*EJ}!x-N<SpFGsgq^fz*ox;@C!5@b64eyXpoN|X+hSw@%Y;Xz;D7=0rXS>`^7hX*$naqM0S3zBHYhK_qBEF3?;m;uQBC4O9AUSGL*$S91ZpIfN>#wBX-f_g4~xHb3*Ivr@GhCozW_281ZpqgfO#as}v_Buq!WnhiXCoeBFfR?9e1zdBJau6SQsJnN`7YKEI*B=NU7;WHz@COzG+`tV6B7hP4i9Q#7<0kOKdkZ&TTmE3^vui6D3<IWP(QA+Hv8;WQVY+dzrq3NS$>86})Af$aTGZF5v5IlI6FVAjp%P2bNgy*om1;(Jbj2E8pTxi2C--R}o`w#$?YlN~C;^G;Nqet_{-?ZwtQiA}3ObO__MKTuX=TS49sx_!F)UFy((ci}mpjXu@PG9G(KVUA*^UlG&7lESQHtkjEJZyCzFJC%>Z>ywv)Rr}w_m3-(@LM)u*X7WS;Q4%_T;PuX?94b$O5wV`ONwTPy55!AGl=WIfhjzkS)L(1@aaGG2@-FoiX?Ax}6<jKm`nhpnOaFsubj<D+N^%Adw1Hd7`0MDzPT0sB*X{B)D2+k~3wO_e}GiS+vZn5oJg0>zt3a;tqElS~l|2I%taPxmhQnY02SZK0V9q>Dj|D-jA3|t78tmrdioTr$7ZTH9kUnojWmheKf28)~vp{Y609xL;KwJ`IJwYtJ@C*P6+tN(uaV?+8tMV2MFln(T7_II)$JJdotEsSU(1RLiU4@>3ahUh}7)skL%s+2kYM9Ct(l|RZS$eM%OEPyMX!wN&`z@Ep+*>8a6|gf75b<Wwy8}z{~TMW;0-T%gG36g(h!fAGaD|_D1WGvlQw{T5R!YjDPGP_GxF@WHFSl=w%$XGk0HhyFFcP7AlfDMD8eZByHK5fR(=1yT!tp%<A3X2jrxSK2#xU16{&Je+vl@RY9JQllE%Rg#4H<J#BO%9kiq&Zu#s418%^+(qvBKnLiKQR}@^+$o)b>y{jH7`MV<y#_k2S?_F=3HEbFkMv<U&+J@p8w&$Qvh_m>jBA_})=xnZ2@~d_-0AmE}#Alzbi4lp;MGZYdNGmWSVs^xgd6xpqx=pwk_`Def$kj!^bcwM-%0wsD=htrDn)z+k*v$e)5w#xd*kEu%Tk4mc$DZ4v7Ou-AK&gH=Y&Q1Wq+1D{By*c=k|8oV0Ke$Vy=CQI>9V!z;C-`d(Gw3`-nizx1qBUA+ZP0X9>2C`kTX286r`(?x4WQdLuW7b3*3ER)b=?nkc=Q(RY2n#p#@O;_%7GTMOB8MOO&m_N{q??qPx0_ML#M!7LYS6a1tuorGDkuhOMoj@<@8iv3K1J9q&2;KMbMhLtlf_w_GybM3GKtsdqChqCmzrqLgc?azS?z?&Fpn)VfbIBC4I>X+XFP{8dx#*u2@FfPMEqjQ>&5K|AmTLxq_dLmNNZ8$aq?>35yE2`!D~gWuVklHeekMO}+WZ|rQ?ZVZgp?NpA`cgE1vsnw2DbA~S$XrPi+iu#237h)}*a$G`IQfTi|5Kniv>IREu8|n_~QOVQ^71LBTZ<MKqHmM%CYe-yJ<G!gbTWQh_i`upB3iwZF<^Rcql!>6Oy&PZ$@foC}*%cf7t!FN90?UN-vc~aYn$n<slIkWXEYG(36_oFyn7)Ty^qSlY{d?Q3JJ-xbm=DT%1129|qq{>huP4wNfy)a-CNJAFv^iu5G)l}gY_wf<;R{_W6oH^3;y)__T`bWARSRFovyES4y)c9{LIo$-`I}k4db>`ws;>JAe<%>oErOvyf`+Y?Rrt_3;#-U&z}Fbh2ckLd6E+i1hN*7h#eMNKuuxzgz-ahHI>v76$rJd{)`OF%?*bq_0cz>hf##pKK^q1L$UBUD?C794Z41~dxON~0G;Ix%k4WDRkS;Znx&Qlq$bo)n-wx^54cNjU6SX(^yVh+ffT-ue0b5KD+MfPCGg0fJDQOd}1@0K^h)S@2d9i{u6gg|q3xf&C495g(c1RLc53<(Y;$a9~+0J`;0jYN0A{$c6_7)pk#ahtPS!3f2t^AAG@VOgUmoLAJ0u1_25aAa6VUJ!9tg9|M^!c?N?-ubp$I{&b{&`gjeZK}ZuMh|Yg=^llG|8nK#dSyarks4Ir@{*Zg=u|_-ygiZ0Dw9vYj=%WW6wbSZJDBtOpKqT_wO+6*P`%wuoFe_mMc=!;O`D&er*eU>-5cBTuy2pwytHNd$R#{(2d4A<gSQZy(bs!G`T+-a%6@hayz)N9Rr}1;u`x1I^3_BO`sh%97G`4v10>4vZnSJU*pvrnor8K5cw*MeBH2S)pH0i49ldRQJ^lm_pg)2uAHx3sb7fcl-(w(XG}O45T)C`Ycqijvqd7HZN@>E!sT+t&0i<RCHRVSJ~?+2eSoevn%Z7W$U(3s6MCf^_I2HaRpfC|QU0bP=oDAts2nuKE>(jGRD6fm^Y<0u`voC#($<0toV_UnkIO8&4Oq4bS-53xdI0K`Vb&as3v{qFu7VzKm@c6x0%d8D@;3BQ&45N2A6A_RvxTv$;my4Bft7h<JNAqtWJ;Sgaa*h6hx^(j4q9$fM&ld=bZO>z2OQuEGYga%%^M{EO!Ph?Zxrg7#vDr+Q^Iodv?u4B;=%Dt6!0zcHut2ddm)evPEh5lb>+c8*UI<;cJJODAymV~L~~(g(|3xqTUmlewTQYd!!`?u(F;<e?6$NtH;N33cy7miI!1Zz;kQI3RMqAuG^4*H{)WcScmGs5mG3(%%jHVd;xw$vsWTa#@(2p*)6psG<!M?9{HcyrMkD-chmCSsq%pV&>sh$^-=|QgW!WhkJ?5aLn-afLEb@@`_CMqq<yB%W^^bW*k82gKt<ziEKBXT>oI+8W;EbOR3t%*~ZRZnC{xv1g8oGxFN2|*}zn>nz5-7_2kP$#lPk9$yq^A%%!?g_W1$|B1i&Y@LkG}u&;=+21$a*S+wab6~`SY*;{bhY0g*RXf+A_iyuOmOdrQa)wrCIaNrnK5r*BuO%ag}+rs?B@6n-KnVCc@0|%Utvx0WeT<P_0D6#M#Hs_|5{L_$@C`^T8LS`J#6t_NQ2q!@h%W4Pm~VZM@$90RnlkTL"""
assert len(packed)==5272
exec(zlib.decompress(base64.b85decode(packed)).decode())

V=range(12)
@cache
def bits(m):
    return tuple(i for i in V if m>>i&1)
def av(u,v):
    return 1+12*u+v

@cache
def base(p,q,l):
    c=[];top=144
    def add(vs,k,exact):
        nonlocal top
        fn=CardEnc.equals if exact else CardEnc.atleast
        t=fn(lits=vs,bound=k,top_id=top,encoding=1)
        c.extend(t.clauses);top=max(top,t.nv)
    for u in V:
        add([av(u,v) for v in V if u!=v],3 if u<p else 4,u<p)
    for v in V:
        low=p<=v<p+q
        add([av(u,v) for u in V if u!=v],3 if low else 4,low)
    add([av(u,v) for u in range(p) for v in range(p,p+q)],l,True)
    return top,c

def W(B,e,s,i):
    return B+64*e+1+3*i+s

@lru_cache(maxsize=1024)
def direct(B,e,u,v):
    w=lambda s,i:W(B,e,s,i)
    c=[[w(0,u)],[w(1,v)]]
    for i in V:
        a,b,d=[w(s,i) for s in range(3)]
        c.extend(([a,b,d],[-a,-b],[-a,-d],[-b,-d]))
    t=CardEnc.atmost([w(2,i) for i in V],bound=2,top_id=B+64*e+36,encoding=1)
    assert t.nv<=B+64*(e+1)
    c.extend(t.clauses)
    # The same av(i,j) is used for every heavy-arc witness.
    c.extend([-w(0,i),-w(1,j),-av(i,j)]
             for i in V for j in V if i!=j and (i,j)!=(u,v))
    return c

def minimal(vals):
    out=[]
    for a in sorted(set(vals),key=lambda a:(a.bit_count(),a)):
        if not any((a&b)==b for b in out):out.append(a)
    return out

# A small sub-CNF of the strengthened direct formula. The only overlap
# exclusions are those verified independently from the definitions in turn 7.
# A real cut implies one of the listed masks, even when only inclusion-minimal
# masks are retained. For two tracked wings keep their correlation.
def obstruction(B,edges,which):
    h=len(edges);top=B+64*h;c=[]
    by=defaultdict(list)
    for e in which:
        u,v=edges[e];by[(0,v)].append(e);by[(1,u)].append(e)
    for (s,k),es in by.items():
        for a,b in combinations(es,2):
            c.extend([-W(B,a,s,i),-W(B,b,s,i)] for i in V)
    for e in which:
        u,v=edges[e]
        L=len(by[0,v])>1;R=len(by[1,u])>1
        if not L and not R:continue
        d=domain(e)
        assert d
        masks={}
        def flag(s,m):
            nonlocal top
            if (s,m) not in masks:
                top+=1;masks[s,m]=top
                c.extend([-top,W(B,e,s,i)] for i in bits(m))
            return masks[s,m]
        if L and R:
            pairs=defaultdict(list)
            for xy in d:pairs[xy>>12].append(xy&4095)
            xs=[]
            for x in sorted(pairs):
                g=flag(0,x);xs.append(g)
                c.append([-g]+[flag(1,y) for y in minimal(pairs[x])])
            c.append(xs)
        elif L:
            c.append([flag(0,x) for x in minimal(xy>>12 for xy in d)])
        else:
            c.append([flag(1,y) for y in minimal(xy&4095 for xy in d)])
    return c

def check(p,q,l,row,typ,anchor):
    edges=[(u,v) for u in V for v in bits(row[u])]
    h=len(edges);B,bc=base(p,q,l)
    which=tuple(e for e in range(h) if typ==2 or anchor>>e&1)
    core=obstruction(B,edges,which)
    with Glucose4(bootstrap_with=core,with_proof=True) as src:
        assert not src.solve()
        pf=src.get_proof() or []
    learned=[]
    with Minisat22(bootstrap_with=core) as checker:
        for line in [*pf,"0"]:
            if line.startswith("d"):continue
            t=list(map(int,line.split()))
            assert t[-1]==0
            c=t[:-1]
            assert not checker.propagate(assumptions=[-a for a in c])[0]
            if not c:break
            checker.add_clause(c);learned.append(c)
    fixed=[[av(u,v) if row[u]>>v&1 else -av(u,v)]
           for u in range(p,12) for v in V if not p<=v<p+q and u!=v]
    with Minisat22(bootstrap_with=bc) as full:
        full.append_formula(fixed)
        for e,(u,v) in enumerate(edges):full.append_formula(direct(B,e,u,v))
        full.append_formula(core)
        full.conf_budget(40)
        raw=full.solve_limited()
        assert raw is not True
        if raw is None:
            # Valid RUP additions for a sub-CNF are also valid for the full CNF.
            full.append_formula(learned)
            assert not full.solve()
    text="".join(" ".join(map(str,c))+" 0\n" for c in learned)+"0\n"
    return int(raw is None),len(learned)+1,text.encode()

start=time.monotonic()
digest=hashlib.sha256()
compressor=zlib.compressobj(5)
compressed_size=0
allstats=Counter()
expected=[(72,4),(222,81),(145,82),(136,72),(233,77),(302,114),
          (198,100),(197,129),(161,109),(121,100),(9398,435)]
for pi,(r,p,q,l,h) in enumerate(profiles):
    lib.init(p,q,l);st=Counter()
    for i,(row,wt) in enumerate(rows(r,p,q,h)):
        typ=lib.classify(I12(*row),info)
        if typ not in (1,2):continue
        fallback,steps,text=check(p,q,l,row,typ,info[1])
        frame=struct.pack("<BHI",pi,i,len(text))+text
        digest.update(frame);compressed_size+=len(compressor.compress(frame))
        st.update(star=int(typ==1),tree=int(typ==2),labeled=wt,
                  proof_reuse=fallback,RUP=steps)
        if time.monotonic()-start>260:
            print("BUDGET after",pi,i,"profile partial",dict(st),
                  "previous profiles",dict(allstats),"digest",digest.hexdigest(),flush=True)
            raise SystemExit
    assert (st["star"],st["tree"])==expected[pi]
    allstats.update(st)
    print("PROFILE",pi,(r,p,q,l,h),dict(st),"elapsed",round(time.monotonic()-start,1),
          "cumulative",digest.hexdigest(),flush=True)
compressed_size+=len(compressor.flush())
print("COMPLETE",dict(allstats),"compressed proof bytes",compressed_size,
      "regenerable proof archive SHA256",digest.hexdigest())
```
