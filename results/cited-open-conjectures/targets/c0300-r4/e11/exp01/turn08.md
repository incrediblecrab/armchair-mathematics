```python
import base64, zlib, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

start = monotonic()
kernel_code = r"""c-oyA+j85w@jYKbr&A6g!iq%MPGbr>GwDobI-RCDr}dM=<KYD|X;C0eQu0N1zP-BuD3KH;CzZz}F1w4xVsBW!`%5CibQN)9>Zi9^kyP<=_O3Bl6#i3lAdHJlWUZ01iV{)n4ebG?NzfT85^>ucN-`MZev5;BsFlcyh!;G%DS2zzH4m$-n7vz-fME!K$;;dixdCgtdhjz_0k40%sp^3%IdE}?BZ){8!Hp{;NGc0Pjf89pUabmYTv=l>ohI&U4J4-@tt;bk3v+W5tdg`!#7$T|r>XTw+TeM306fp~Fk6YLgR{<($Oso!kYy?2C3EWpULh}v>GXXf)_#%rKzHsZ>8jx0#e3HevZAtp#;e}mH(o56JjCf|dN!K5??9fburmJT=f>up0Y79-urpV7J{$Av@r8%~n^#&i+7Z81Ed{s|WpXQcWcbltb6he#2dPT|`V^mme1=4=hrju??_CET3teai-gW3PADf{E6D)AIfCU1EI0Vf=&W6|wCAzNwUw13>=yrc)<dlsY%OlUe_a_^#rc<Dd-9UGN4cw{k*$mNCFQ|Ks<&bdY->Suk5oV&SjNKA)T{fckY_!|WJS#v2o|#(TeRiKs_IwJQA@qXbQlL}M#B)oVE!=x}3>NO|P8v#cEXCo#Ilr(=GB_K3y0Gt?yeXS8K=~Iuvi6y)=i8jgodCQ3RJgY7lY`uDvFeQmOtMWwrVrL_gUqd9=9^|X^T{S3=BqNk34k}tCvLMFw7Vf`Y<<^)8CcWGhh_52EkYQZ3@m3LPR|H&wS@AfG(goY0>Yj9tF&^rLrN%G6lUJomSF7_K1}R0^1<1cRszyWrY%@EvDu_YL_W)}6ORV?vd12X3LB2+N?Y-1Kw-NrEL_B2RhhvrH@Tk_xDKlGYy;4*bORXh45|P6N?M3o<R=y$93Re;qO3gALha_mlEc0uLWr~!JxjOaZb#ti`Qd}{N0wD!?N#Bgc~SbQk<E=N=0=fKewAdxD4)uTFRAeWA;jSD;DrJ4gbOu4tO<R|3In&b%!)it%4G@Kxy=27D@>&M<sX0i=f5x<af(tf7W}C+Rwb8{%S0s0)pFQWbOe<LQUI4!9V~VSV4x*cVPRT(!STgxW(<&pl8IHC=2bx?O2>GmK-hRXos4M81^WmpHg=Ai42T_<L^s8d7qWMveFmkMf}L5aNhJ~G3K~bU-ND$IfiIYYR}NP21g)RLK|=U&&d>YcFJ`c%q)Pm>cGLKiaV3WHWOF|)`Tx7KUv?92O)KzDnASUZKqOr8eG}L^@R5tJsRQg_qeEYM26^z(W=z2!E9tX;D=z2m9_VKyi7;$YNG0Su@Jo)3eb6OeLY`qI5e4ajEP?+B#V~RacZ5+$BDVuqbKjw;*qFu;4Z>yKj0fF)-ofPE6u@DRcRd@d39cC~edo~!CYN5rKGKNAZZ8Jt$aQSno{TSRuOFypp#m1FsfM)e>Hrto$ABarKp{}=HmZ%xBXjV^B_EV*U}D{H<_9^HG~5S<rw0sRrx&T86goYSFhME9slm$v%EQR7e2ds1A&Q35=*Fk;B<>+%(ntJep@~57TIMHgL@wby8<7Cg)WtsH>$^i_4xJ{jjP%I{8P1<9ZKs+`R8J}}tj!s0#g*0y2^@EoCLNc<;iH2X8Z!o7jkrxGaocnc$CXq_6@`37@e9i6X{9_&K?>q@wu|t$<Y$lfm4k=EjlsUABS?aG8>nT|M(WEPbaJ4AhNTmLF!qZ9*(nB<M0M~3aX?VZQ@`TVF!jsQ_#$R1(@gmqc#;xX`j3Ks5yrfBN;=}`tBVn?ij7|M{rA!L@plKF6L^oHh40CC=RF-eL`#1cz!oBV5Z4~tjHvn>!=FRJ4V}^R5p^aLKs)<HKc0U&r)QteFD~e0^68`F;PBthK5ByX(P5e|rVROo<7>K5om2s*yR=FzE}9W&E-XO-s4)a*BA6uEHHwZDvQ_1_u5R0zl5^3HK21-aU*dvoUB=rBBweIGT&zJu*HS~*JvN|n?P{of+-FD{9<C>liQyaEImD=Hh{0^_kz=lU3|6qPC(;fO_09vLbM#uWcRKdG!{{lXr&BgDO=ke_1yD(kIQ(VAQrn^BvM+iZGR|^oGwbeztxZ$y_RgCwkGQ*XIdcvK;{L=JxlWD+2$@5mG-T#08+LlcK}aS}n5EeDCA+rn1+w?@au6AQHJ&{N*q4_YQFh<hS*=wu!{8ea#m_iG$mBuVuqP?+cqnt~HC5U`AqP54WD6|FPpt&&u+Bn4FZ9y{cKGtrQRAx@TuP3zD^b?eM~1gOK?8F1IKefH&meeWdBckFJg9u4gz1FL#y@c^bz;xrAzruzQRy)zYqB9cnUNkQAQRnep#tYG#W&c2N>#zQ)#`VIOlAJN0fH)TR&MY0m>9B!X`+`KCZgm8N<v;)<aGt<6H;Hmz)Lo+!11uY!~cAwd@~G6C;tF9U|4Gx>FUDJKY1Z|+9(ZCv8Ld6sHke^BklV7Y=mW@K)>^PAg@PMg59hQT|wye3tdmDvQ-#sPz<eg8)8DMo}_{Z*0E+75Y(t*vU`QsH$OCEvufSvE3jv=X7w%o!=w>z@ZOaBumSsQ)VA5Sw-eIab&Y?kCn{zn`l1bL(z*XcFo$ZCV2%WBwsigLCG_0@Uw7^Em4ZsV7lx(CC2?i{Zr8W%rQ36~9gf!>mQk@MJ$DP7<;WSrk^FixNNh;xnq3PV1o`X4+b`|F$#V~KGWmw>$V?5iKz82dQL-rIC(B=Oo9LELI)<q(M_?Q$7V65KXKG<}Z3Ji4Ekpwx<AwuqK3xKB-Xokf!_DD!3tp~LU9Rb_y%+iJ-c^)R15^!e{;=@$IC+uv<p@&+oiRLkUVF6Ij_w(_276G*@LD&J9~814C4D>Ag-hu`sr0L|#&KNjB^(wgwk`{gs*)}-X|B^(Y`OK_s^jpedFyv9O=WwxmoU*j0JMGM9vnj7S=~!Li>@K;Lkn~k0={gxe#?{I_sRmb2;m^dub#F}R?W+(QSjUXw?(gvs9PjLZqS|F)X5+cQvRjK#IB4-@S#uL{H-pYl)JjgqcU=!CLKk$2&Ap<aat06pXpR@Y5>OI(pl4wcJ!Zm=>x{oG-{JPa);W5(nj(9w(#?~78l)qAsB#T><Uj8RbU1#HO|KY$}O8)H4fHMrP+ZC`$bcYnRG-nWtLUWW}KK~VmkxNigc$fsfRd8xs{%tk`4Or7+fs+@3pIL0IC<eF<aYqC&oA7rN5InvbDwQ*SR%g&d25@Q^($a7jQD=F7|%Kl2KMxDm2zXG)S{>QP$z|tuRXCq^idrvNok}K>v6651!O2V}!!gu2c|;A01{@%r(q~4ztoM&D-Wz9mJH%wHQL+I34e{e+BpDd8Ox;ttov1Fx?-O9@QL;Sx3pEY@<c-RR_kHxCr}a-HF*PoRIsfmWWRn@0`AEe|<YdeeJpCz$q}jINWV2JSTvaE(5>2rK(Cpqaf|cI%}g04i!sVyMHEb^}-gzI*hm>_Uh>3_EnsA(`G<4KRsSTLt8uA<_{I22;d>_JxFaEka`1=AP@2Djn*SQs1GICcV3Dm^6el1tWAFJpKWIYUk_ADF`+Q^0l^JP?XS+K?ntj3!Ulqp-yww8BOIaX*EwNef@o!q(!(O!Wn%#a*T3gF(+ZmuXUrjJ(Qh-^{FJjTXGvX6ld_`Q!j|?5>!j4*zawzuIsD(lzi{v|rpmonSno3DV(-hz+;RrMr*MdkuQ8czgUYB?G&+g!i?*tD@yEQdkQXu+R!OVvcf4`K<swerL+i@O@~UKcyCgM!0Tyt=WGFANBQ?}87+q3quy7)I=vsOvILl3~+vEKNID$KF%@^z$z)2sB)1w0*Y&4xMb;pxpyWg$WqY28J;W8WLq+oM$QFxdP9^hTqHdCyaKWbGbJy%rC_1b;&(s*U~qHJa_nhTI{kK0x};hZZyrP65}0N?E9_>lUCJ_a`H-ka=4uqQO_M`nj=H&+nsl@-x~3CH}=`2YeO+e~Wn6c2W0MW>o1&3AI4_vVk<KhT06sV{*F!5ZWRwA+jUNg5xa<x3+H(7EV!XISXdi%(g!|G~D0*DV5ayXCOWt>ow!&-HzhRt+v&JnrRoz>5289-~+Z?Jp#Z$o`(?PX|0it#Zw+(r@&4s<3{ONyO!-?v5_yfGmE`TZQ@m0Vg9GE&"""
palette_code = r"""c-oa0+iv1G^qsG8U#xhWP8&)uTjN$8=)+1KX{4(2f-;gxOp^c!N&<ya=G*ri=gy_ef|S_D=jL-y%Zb7yCG#-x-$Lb*$LD8ZSo3bTeZ$Ty-g+f&G?jihXkT61>y7F9Nifh$-txngOl2~TMj6Bm=hGaIw-%A_5<m1)gRNTxeuy243$8b#C^irv0U*0T!%t5o^GC+aF(eb>lC5*jp)Djw#?lty=_%i6dS`5eLR?+5uh<pP0H8rv0|Tb<wLT-`#K?sNHvJ<R%daZ!Pca0=gDvh2KH3n0ElTrT{Vti=ytQd1X*_pQ(tG)t-M=)kbb~?r#x_GGV_Xa_(RMxaHBqVg3m&|**Gx_j1CE#GSX`M>oLS}&9}YfTe7wmdBbX<C_(uBCRLD4%tM04WzPZniKnbIi|JR#|yyGZJ+1=96?{#UGshT>ol>thcZ)W0usAz;5=cXtWn+t!5ID@6l%tf`K`TNXbHHw~qu%dqq9au~DnG<rnvB1sTrak_v*e!5Z5`(Kx48){}P-k1-=tbc9XJxy>Yb8diF*y9GNI|*kzQv7vyhO@)N#bc;e494e=Aq-UwG=)dB9+JZShV>tR&t!jC;m2vROua~hmH>49$eUk9=)a#4W=tm;qw(=QLzH<1<Zng)=ZYhitR9}u&Bs=<g?F;A3I8}wMTCID7o$9<es0C=O`MZd?LxqKR<pxKatdnl{!=In}S?PJrhjmOy({o!n>zJKy>}lNX05lx0$8yQAJ3C$PW`>r${2Fim1??0VGYnZ99GpWrtGZh2{#gEg$}eYbZqqg`svyi!ca;HX7fH(BS`}O$-&R2N{;>#6S246(0u$6hbB_<YOo1CpLYdl}GeDU<Y*BpAU`*xGN@*7oDBFsQ-4MO~`gOWzS(0O-KS(b-c<B6E#ZBteZg%B(z_<Jl1+VXR%7>aY&#vD_%c6JA*RXy(rE{a+0WK#S4XXaRH?co8n$ScmgGGk9$;jhf~{QW+I@=^&ukIPFYF1AzMQ|<)KJ8?uD?};lhFve+%@_qN&v@iDqdc`cO+bt|*23-9!J<8-dTgD(bMqQ^wJVPom#c@s-HQBzlLICDwTdH2;)~tZ8nVB-&ZgSTt>3@2fHB6?ZQwjmFSgWA=4Ed09R!>_KePrpa3eg7d_98feo)rOEV<ZOB_tDs%L{2nDieOlclvI=G&I20QY?7G<mF^@!T%qTPt9#c-;URGVNphe}j$!)X0J%u)ZN$9d3LN>lXn3)kio`yk!R5mDQ89Y$}#8VXwb!N^*4Q4}98t-H<*yTfwXd9beTZdgtHrqwK{ZMN>?e24Laqn`CQq(*-*tRS5ZK(@&`TVyxeRF<V7P6dJC6d`V1)^&q5<cY|<(I^lnc_8%6KKr6dJPI(h`F(+}W88G4xnTx^l7X=YMFXefFIsX?%?kk!s0cueo}n^ws$WaUQ=9G9pN113p)Y4dJ9xk9c;6R$5I3!+@{jCZK#Ifa`=VSvQrHMFt|<bY`G-s$4_o+rHd8TV$~<(*LQdd=LZ(D5RJ<at3ZtnX$~21a>a=io=_vhS5|6<efSme{N?<xx<X&8#-}2(9?C}Ig+&Yu3se(knWg=%}xFTKAKEEXr6v`NOkYN-m+$ONUJiq<66Ww5eVqk!;jB0uq>J7R}+9ibXoiP8BzTuh%GpA(l<Pf)nxOR<&JQ2g1*qtW1X+cf@7bp(mB>"""

driver = r'''
#include <fstream>
int main(int argc,char**argv){
    ck(argc==2);ofstream out(argv[1]);init();
    U first[6]{},alt[6]{},remaining=0;
    levels(13,[&](int n,const vector<string>&L){
        if(n!=13)return;
        for(const auto &p:L){
            Map t(p);if(count(t.deg,t.deg+n,3)>2)continue;
            Kernel k(p,t);
            auto test=[&](U s,U z){
                if(!k.rep(s,z))return;
                unsigned g[27];k.graph(s,z,g);
                CSP c(g,k.nv);
                if(c.test(12000)){++first[c.k];return;}
                int ak=0;
                for(int x=k.nv+1;x<27&&!ak;++x){
                    CSP altroot(g,x);
                    if(altroot.test(12000))ak=altroot.k;
                }
                if(ak)++alt[ak];else ++remaining;
                out<<ak<<" "<<c.k;
                for(auto v:g)out<<" "<<v;
                out<<"\n";
            };
            Orbits(k,k.aut[0]).run<true>(5,true,test);
        }
    });
    for(int j:{2,4,5})cout<<first[j]<<" ";
    for(int j:{2,4,5})cout<<alt[j]<<" ";
    cout<<remaining<<endl;
    out.close();ck(out.good());
}
'''

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

FULL=(1<<27)-1
x=22
demands=[[[8*v+j+1 for j in c] for c in combinations(range(8),6)]
         for v in range(27)]

def sat(g,U,V,k):
    H=FULL^(1<<x)
    anchor=next(bits(U|V))
    clauses=[]
    for i in bits(H):
        clauses.extend(demands[i])
        for j in bits(g[i]&H):
            if i<j:
                clauses.extend([-(8*i+t+1),-(8*j+t+1)] for t in range(8))
    for i in bits(U|V):
        clauses.extend([-(8*i+t+1)] for t in range(8-k,8))
    clauses.extend([(1 if t<3 else -1)*(8*anchor+t+1)] for t in range(8))
    with Solver(name='g3',bootstrap_with=clauses) as so:
        so.conf_budget(3000)
        if not so.solve_limited():
            return False
        model=set(so.get_model())
    pal=[0]*27
    for i in bits(H):
        colors=[t for t in range(8) if 8*i+t+1 in model]
        assert len(colors)>=3
        pal[i]=sum(1<<t for t in colors[:3])
    assert all(not(pal[j]&pal[i]) for i in bits(H) for j in bits(H&g[i]))
    A=B=255
    for i in bits(U): A&=~pal[i]
    for i in bits(V): B&=~pal[i]
    assert min(A.bit_count(),B.bit_count())>=3 and (A&B).bit_count()==k
    return True

def maximal(g,P):
    co=[P&~(a|1<<j) for j,a in enumerate(g)]
    def walk(s,p,y):
        if not p:
            if not y: yield s
            return
        pivot=max(bits(p|y),key=lambda j:(p&co[j]).bit_count())
        for j in bits(p&~co[pivot]):
            b=1<<j
            yield from walk(s|b,p&co[j],y&co[j])
            p^=b
            y|=b
    yield from walk(0,P,0)

def integers(values):
    f=[Fraction(float(x)).limit_denominator(10**6) for x in values]
    d=lcm(*(x.denominator for x in f))
    return d,[x.numerator*(d//x.denominator) for x in f]

def separate(g):
    import networkx as nx
    edges=[(i,j) for i in range(27) for j in bits(g[i]) if j>i]
    G=nx.Graph()
    G.add_nodes_from(range(27))
    G.add_edges_from(edges)
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values())<=3
    assert not any(nx.triangles(G).values())
    sets=np.array(list(maximal(g,FULL)),dtype=np.int64)
    mat=(sets[:,None]>>np.arange(27))&1
    s=linprog(-np.ones(27),A_ub=mat,b_ub=np.ones(len(sets)),method='highs-ds')
    assert s.success,s.message
    _,w=integers(s.x)
    assert min(w)>=0
    def mw(P):
        if not P: return 0
        b=P&-P
        i=b.bit_length()-1
        return max(mw(P^b),w[i]+mw(P&~(b|g[i])))
    M=mw(FULL)
    assert 8*M<3*sum(w)
    print("STRICT",edges,"weights",w,"M",M,"W",sum(w),flush=True)
    raise SystemExit

def exact(g,C,U,V):
    cols=np.array(sorted({s for z in {0,U,V,U|V} for s in maximal(g,C&~z)}),
                  dtype=np.int64)
    A,B=(cols&U)==0,(cols&V)==0
    J=(A&B).astype(np.int8)
    D=np.vstack(((cols[None,:]>>np.array(list(bits(C)))[:,None])&1,A,B)).astype(np.int8)
    s=linprog(-J,A_ub=-D,b_ub=np.full(len(D),-3/8),
              A_eq=np.ones((1,len(cols))),b_eq=[1],method='highs-ds')
    if s.status==2:
        separate(g)
    assert s.success,s.message
    pos=np.flatnonzero(s.x>0)
    T,h=integers(s.x[pos])
    mass=D[:,pos].astype(object)@np.array(h,dtype=object)
    assert sum(h)==T and min(h)>=0 and min(mass)*8>=3*T
    lower=Fraction(sum(int(J[j])*t for j,t in zip(pos,h)),T)
    den,y=integers(-s.ineqlin.marginals)
    assert min(y)>=0
    price=den*J.astype(object)
    for row,t in zip(D,y):
        if t: price+=t*row.astype(object)
    upper=Fraction(8*int(max(price))-3*sum(y),8*den)
    assert lower==upper
    if 8*lower<1:
        separate(g)
    return lower,(T,[(int(cols[j]),t) for j,t in zip(pos,h)],den,y)

with tempfile.TemporaryDirectory(prefix="ht27_d5_") as tmp:
    path=Path(tmp)
    unpack=lambda s:zlib.decompress(base64.b85decode(s)).decode()
    (path/"run.cc").write_text(unpack(kernel_code)+unpack(palette_code)+driver)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"run.cc"),
                    "-o",str(path/"run")],check=True)
    out=path/"rest.txt"
    p=subprocess.run([str(path/"run"),str(out)],capture_output=True,
                     text=True,check=True,timeout=210)
    a,b,c,i,j,l,unresolved=map(int,p.stdout.split())
    expected=75102167
    assert a+b+c+i+j+l+unresolved==expected
    print("d=5 native exact optima (2,4,5 eighths): first root",(a,b,c),
          "alternate root",(i,j,l),"no certified root",unresolved,
          "seconds",round(monotonic()-start,1),flush=True)
    # First take care of any graph lacking a witness at every root. Then
    # maximize at the fixed first root, even where an alternate already passed.
    records=sorted([tuple(map(int,line.split())) for line in out.read_text().splitlines()],
                   key=lambda r:r[0]!=0)
    assert len(records)==i+j+l+unresolved
    hist=Counter({Fraction(1,4):a,Fraction(1,2):b,Fraction(5,8):c})
    chosen=hist.copy()
    chosen.update({Fraction(1,4):i,Fraction(1,2):j,Fraction(5,8):l})
    seen={Fraction(t) for t in ('1/4','3/8','7/16','15/32','1/2','9/16','7/12','5/8')}
    methods=Counter()
    for idx,(ak,k,*g) in enumerate(records):
        if monotonic()-start>279:
            break
        assert len(g)==27
        u,v=bits(g[x])
        C=FULL&~(1<<x|g[x])
        U,V=g[u]&C,g[v]&C
        S=U|V
        assert not U&V and S
        if k==2:
            assert any(g[t]&S for t in bits(S))
        elif k==4:
            assert any(g[d]&S&~(1<<a|1<<b) for a in bits(S)
                       for b in bits(g[a]&C) for d in bits(g[b]&C&~(1<<a)))
        else:
            assert k==5
        if sat(g,U,V,k):
            opt=Fraction(k,8)
            methods['SAT']+=1
        else:
            opt,cert=exact(g,C,U,V)
            assert opt<=Fraction(k,8)
            methods['rational LP']+=1
            if opt not in seen:
                print("New exact optimum",str(opt),"x",x,"adjacency masks",g,
                      "(T,core_mask_counts,dual_den,dual_nums)",cert,flush=True)
                seen.add(opt)
        hist[opt]+=1
        if ak:
            chosen[Fraction(ak,8)]-=1
        chosen[opt]+=1
    print("d=5 fixed-first-root certified histogram",
          {str(p):h for p,h in sorted(hist.items()) if h},
          "unverified",expected-sum(hist.values()),"fallback methods",dict(methods),
          flush=True)
    print("d=5 one-certified-root-per-graph histogram",
          {str(p):h for p,h in sorted(chosen.items()) if h},
          "unverified",expected-sum(chosen.values()),
          "seconds",round(monotonic()-start,1),flush=True)
```
