```python
import base64, zlib, shutil, subprocess, tempfile
from pathlib import Path

packed = r"""c-oyA+j85w@jYKbr&A6g!iq%MPGbr>GwDobI-RCDr}dM=<KYD|X;C0eQu0N1zP-BuD3KH;CzZz}F1w4xVsBW!`%5CibQN)9>Zi9^kyP<=_O3Bl6#i3lAdHJlWUZ01iV{)n4ebG?NzfT85^>ucN-`MZev5;BsFlcyh!;G%DS2zzH4m$-n7vz-fME!K$;;dixdCgtdhjz_0k40%sp^3%IdE}?BZ){8!Hp{;NGc0Pjf89pUabmYTv=l>ohI&U4J4-@tt;bk3v+W5tdg`!#7$T|r>XTw+TeM306fp~Fk6YLgR{<($Oso!kYy?2C3EWpULh}v>GXXf)_#%rKzHsZ>8jx0#e3HevZAtp#;e}mH(o56JjCf|dN!K5??9fburmJT=f>up0Y79-urpV7J{$Av@r8%~n^#&i+7Z81Ed{s|WpXQcWcbltb6he#2dPT|`V^mme1=4=hrju??_CET3teai-gW3PADf{E6D)AIfCU1EI0Vf=&W6|wCAzNwUw13>=yrc)<dlsY%OlUe_a_^#rc<Dd-9UGN4cw{k*$mNCFQ|Ks<&bdY->Suk5oV&SjNKA)T{fckY_!|WJS#v2o|#(TeRiKs_IwJQA@qXbQlL}M#B)oVE!=x}3>NO|P8v#cEXCo#Ilr(=GB_K3y0Gt?yeXS8K=~Iuvi6y)=i8jgodCQ3RJgY7lY`uDvFeQmOtMWwrVrL_gUqd9=9^|X^T{S3=BqNk34k}tCvLMFw7Vf`Y<<^)8CcWGhh_52EkYQZ3@m3LPR|H&wS@AfG(goY0>Yj9tF&^rLrN%G6lUJomSF7_K1}R0^1<1cRszyWrY%@EvDu_YL_W)}6ORV?vd12X3LB2+N?Y-1Kw-NrEL_B2RhhvrH@Tk_xDKlGYy;4*bORXh45|P6N?M3o<R=y$93Re;qO3gALha_mlEc0uLWr~!JxjOaZb#ti`Qd}{N0wD!?N#Bgc~SbQk<E=N=0=fKewAdxD4)uTFRAeWA;jSD;DrJ4gbOu4tO<R|3In&b%!)it%4G@Kxy=27D@>&M<sX0i=f5x<af(tf7W}C+Rwb8{%S0s0)pFQWbOe<LQUI4!9V~VSV4x*cVPRT(!STgxW(<&pl8IHC=2bx?O2>GmK-hRXos4M81^WmpHg=Ai42T_<L^s8d7qWMveFmkMf}L5aNhJ~G3K~bU-ND$IfiIYYR}NP21g)RLK|=U&&d>YcFJ`c%q)Pm>cGLKiaV3WHWOF|)`Tx7KUv?92O)KzDnASUZKqOr8eG}L^@R5tJsRQg_qeEYM26^z(W=z2!E9tX;D=z2m9_VKyi7;$YNG0Su@Jo)3eb6OeLY`qI5e4ajEP?+B#V~RacZ5+$BDVuqbKjw;*qFu;4Z>yKj0fF)-ofPE6u@DRcRd@d39cC~edo~!CYN5rKGKNAZZ8Jt$aQSno{TSRuOFypp#m1FsfM)e>Hrto$ABarKp{}=HmZ%xBXjV^B_EV*U}D{H<_9^HG~5S<rw0sRrx&T86goYSFhME9slm$v%EQR7e2ds1A&Q35=*Fk;B<>+%(ntJep@~57TIMHgL@wby8<7Cg)WtsH>$^i_4xJ{jjP%I{8P1<9ZKs+`R8J}}tj!s0#g*0y2^@EoCLNc<;iH2X8Z!o7jkrxGaocnc$CXq_6@`37@e9i6X{9_&K?>q@wu|t$<Y$lfm4k=EjlsUABS?aG8>nT|M(WEPbaJ4AhNTmLF!qZ9*(nB<M0M~3aX?VZQ@`TVF!jsQ_#$R1(@gmqc#;xX`j3Ks5yrfBN;=}`tBVn?ij7|M{rA!L@plKF6L^oHh40CC=RF-eL`#1cz!oBV5Z4~tjHvn>!=FRJ4V}^R5p^aLKs)<HKc0U&r)QteFD~e0^68`F;PBthK5ByX(P5e|rVROo<7>K5om2s*yR=FzE}9W&E-XO-s4)a*BA6uEHHwZDvQ_1_u5R0zl5^3HK21-aU*dvoUB=rBBweIGT&zJu*HS~*JvN|n?P{of+-FD{9<C>liQyaEImD=Hh{0^_kz=lU3|6qPC(;fO_09vLbM#uWcRKdG!{{lXr&BgDO=ke_1yD(kIQ(VAQrn^BvM+iZGR|^oGwbeztxZ$y_RgCwkGQ*XIdcvK;{L=JxlWD+2$@5mG-T#08+LlcK}aS}n5EeDCA+rn1+w?@au6AQHJ&{N*q4_YQFh<hS*=wu!{8ea#m_iG$mBuVuqP?+cqnt~HC5U`AqP54WD6|FPpt&&u+Bn4FZ9y{cKGtrQRAx@TuP3zD^b?eM~1gOK?8F1IKefH&meeWdBckFJg9u4gz1FL#y@c^bz;xrAzruzQRy)zYqB9cnUNkQAQRnep#tYG#W&c2N>#zQ)#`VIOlAJN0fH)TR&MY0m>9B!X`+`KCZgm8N<v;)<aGt<6H;Hmz)Lo+!11uY!~cAwd@~G6C;tF9U|4Gx>FUDJKY1Z|+9(ZCv8Ld6sHke^BklV7Y=mW@K)>^PAg@PMg59hQT|wye3tdmDvQ-#sPz<eg8)8DMo}_{Z*0E+75Y(t*vU`QsH$OCEvufSvE3jv=X7w%o!=w>z@ZOaBumSsQ)VA5Sw-eIab&Y?kCn{zn`l1bL(z*XcFo$ZCV2%WBwsigLCG_0@Uw7^Em4ZsV7lx(CC2?i{Zr8W%rQ36~9gf!>mQk@MJ$DP7<;WSrk^FixNNh;xnq3PV1o`X4+b`|F$#V~KGWmw>$V?5iKz82dQL-rIC(B=Oo9LELI)<q(M_?Q$7V65KXKG<}Z3Ji4Ekpwx<AwuqK3xKB-Xokf!_DD!3tp~LU9Rb_y%+iJ-c^)R15^!e{;=@$IC+uv<p@&+oiRLkUVF6Ij_w(_276G*@LD&J9~814C4D>Ag-hu`sr0L|#&KNjB^(wgwk`{gs*)}-X|B^(Y`OK_s^jpedFyv9O=WwxmoU*j0JMGM9vnj7S=~!Li>@K;Lkn~k0={gxe#?{I_sRmb2;m^dub#F}R?W+(QSjUXw?(gvs9PjLZqS|F)X5+cQvRjK#IB4-@S#uL{H-pYl)JjgqcU=!CLKk$2&Ap<aat06pXpR@Y5>OI(pl4wcJ!Zm=>x{oG-{JPa);W5(nj(9w(#?~78l)qAsB#T><Uj8RbU1#HO|KY$}O8)H4fHMrP+ZC`$bcYnRG-nWtLUWW}KK~VmkxNigc$fsfRd8xs{%tk`4Or7+fs+@3pIL0IC<eF<aYqC&oA7rN5InvbDwQ*SR%g&d25@Q^($a7jQD=F7|%Kl2KMxDm2zXG)S{>QP$z|tuRXCq^idrvNok}K>v6651!O2V}!!gu2c|;A01{@%r(q~4ztoM&D-Wz9mJH%wHQL+I34e{e+BpDd8Ox;ttov1Fx?-O9@QL;Sx3pEY@<c-RR_kHxCr}a-HF*PoRIsfmWWRn@0`AEe|<YdeeJpCz$q}jINWV2JSTvaE(5>2rK(Cpqaf|cI%}g04i!sVyMHEb^}-gzI*hm>_Uh>3_EnsA(`G<4KRsSTLt8uA<_{I22;d>_JxFaEka`1=AP@2Djn*SQs1GICcV3Dm^6el1tWAFJpKWIYUk_ADF`+Q^0l^JP?XS+K?ntj3!Ulqp-yww8BOIaX*EwNef@o!q(!(O!Wn%#a*T3gF(+ZmuXUrjJ(Qh-^{FJjTXGvX6ld_`Q!j|?5>!j4*zawzuIsD(lzi{v|rpmonSno3DV(-hz+;RrMr*MdkuQ8czgUYB?G&+g!i?*tD@yEQdkQXu+R!OVvcf4`K<swerL+i@O@~UKcyCgM!0Tyt=WGFANBQ?}87+q3quy7)I=vsOvILl3~+vEKNID$KF%@^z$z)2sB)1w0*Y&4xMb;pxpyWg$WqY28J;W8WLq+oM$QFxdP9^hTqHdCyaKWbGbJy%rC_1b;&(s*U~qHJa_nhTI{kK0x};hZZyrP65}0N?E9_>lUCJ_a`H-ka=4uqQO_M`nj=H&+nsl@-x~3CH}=`2YeO+e~Wn6c2W0MW>o1&3AI4_vVk<KhT06sV{*F!5ZWRwA+jUNg5xa<x3+H(7EV!XISXdi%(g!|G~D0*DV5ayXCOWt>ow!&-HzhRt+v&JnrRoz>5289-~+Z?Jp#Z$o`(?PX|0it#Zw+(r@&4s<3{ONyO!-?v5_yfGmE`TZQ@m0Vg9GE&"""
lib = zlib.decompress(base64.b85decode(packed)).decode()

solver = r'''
const unsigned ALL=(1u<<27)-1;
U domain[256]{},disj[56]{};
int maskof[56]{},num[256]{};
void init(){
    int n=0;
    for(int a=0;a<256;++a)if(pc(a)==3){maskof[n]=a;num[a]=n++;}
    ck(n==56);
    for(int a=0;a<256;++a)for(int j=0;j<56;++j)
        if(!(maskof[j]&~a))domain[a]|=bit(j);
    for(int j=0;j<56;++j)disj[j]=domain[255^maskof[j]];
}
struct CSP{
    unsigned adj[27],near[27][3]{},C,Uset,Vset;
    int pal[27]{},x,k=5,a=-1,b=-1,c=-1,d=-1,gas;
    using Dom=array<U,27>;
    CSP(unsigned *g,int root):x(root){
        memcpy(adj,g,sizeof adj);
        int u=ix(adj[x]),v=ix(adj[x]&(adj[x]-1));
        C=ALL&~((1u<<x)|adj[x]);Uset=adj[u]&C;Vset=adj[v]&C;
        ck(!(Uset&Vset));
        unsigned S=Uset|Vset;
        for(unsigned t=Uset;t;t&=t-1){
            int i=ix(t);unsigned h=adj[i]&Vset;
            if(h){a=i;b=ix(h);k=2;break;}
        }
        for(unsigned t=C;t;t&=t-1){
            int i=ix(t);near[i][0]=adj[i]&C;
            for(unsigned y=near[i][0];y;y&=y-1)near[i][1]|=adj[ix(y)]&C;
            near[i][1]&=~((1u<<i)|near[i][0]);
            for(unsigned y=near[i][1];y;y&=y-1)near[i][2]|=adj[ix(y)]&C;
            near[i][2]&=~((1u<<i)|near[i][0]);
            // Look for a SIMPLE three-edge path, including when a different
            // two-edge path joins the same endpoints.
            if(k==5&&(S&(1u<<i))){
                for(unsigned y=near[i][0];y&&k==5;y&=y-1){
                    int j=ix(y);
                    for(unsigned z=adj[j]&C&~(1u<<i);z;z&=z-1){
                        int l=ix(z);unsigned h=adj[l]&S&~((1u<<i)|(1u<<j));
                        if(h){a=i;b=ix(h);c=j;d=l;k=4;break;}
                    }
                }
            }
        }
    }
    bool search(unsigned left,const Dom &D){
        if(!left)return true;
        if(--gas<0)return false;
        int n=100,v=-1;
        for(unsigned h=left;h;h&=h-1){
            int i=ix(h),s=pc(D[i]);
            if(s<n){v=i;n=s;if(s==1)break;}
        }
        left^=1u<<v;
        for(U opts=D[v];opts&&gas>=0;opts&=opts-1){
            int j=ix(opts);Dom E=D;
            U allow[3]={disj[j],~disj[j],~bit(j)};
            bool ok=true;
            for(int r=0;r<3&&ok;++r)
                for(unsigned h=near[v][r]&left;h;h&=h-1)
                    if(!(E[ix(h)]&=allow[r])){ok=false;break;}
            if(ok&&search(left,E)){pal[v]=maskof[j];return true;}
        }
        return false;
    }
    bool test(int budget){
        Dom D{};unsigned S=Uset|Vset;
        for(unsigned h=C;h;h&=h-1)D[ix(h)]=domain[255];
        for(unsigned h=S;h;h&=h-1){
            int i=ix(h);
            D[i]=domain[k==2?((Uset&(1u<<i))?31:47):(k==4?15:7)];
        }
        if(k==2){D[a]=bit(num[19]);D[b]=bit(num[44]);}
        if(k==4){D[a]=bit(num[7]);D[b]=bit(num[11]);D[c]=bit(num[56]);D[d]=bit(num[196]);}
        gas=budget;
        if(!search(C,D))return false;
        int A=255,Bv=255;
        for(unsigned h=C;h;h&=h-1){
            int i=ix(h);
            ck(pc(pal[i])==3);
            for(unsigned j=adj[i]&C;j;j&=j-1)ck(!(pal[i]&pal[ix(j)]));
            if(Uset&(1u<<i))A&=~pal[i];
            if(Vset&(1u<<i))Bv&=~pal[i];
        }
        ck(pc(A)>=3&&pc(Bv)>=3&&pc(A&Bv)==k);
        // Matching upper bound valid at every denominator:
        // adjacent marked vertices use >=6/8; marked endpoints of a
        // three-edge path overlap by <=2/8 and use >=4/8; one uses >=3/8.
        if(k==2)ck((S&(1u<<a))&&(S&(1u<<b))&&(adj[a]&(1u<<b)));
        if(k==4)ck((S&(1u<<a))&&(S&(1u<<b))&&
            (adj[a]&(1u<<c))&&(adj[c]&(1u<<d))&&(adj[d]&(1u<<b))&&a!=b);
        return true;
    }
};
'''
driver = r'''
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    vector<string> lev[16];
    init();
    levels(15,[&](int n,const vector<string>&p){if(n==11||n==15||n==14)lev[n]=p;});
    for(int n:{15,11,14}){
        int d=31-2*n;
        U hist[6]{},expected=n==15?456516:n==11?3637027:14980496,issues=0,done=0;
        size_t ki=0;
        for(;ki<lev[n].size();++ki){
            if(sec()>258)break;
            const auto &p=lev[n][ki];
            Map t(p);
            if(2*count(t.deg,t.deg+n,3)>d)continue;
            Kernel k(p,t);
            auto check=[&](U s,U z){
                if(!k.rep(s,z))return;
                unsigned g[27];k.graph(s,z,g);
                CSP problem(g,k.nv);
                if(problem.test(12000))++hist[problem.k];
                else{
                    ++issues;
                    if(issues<=6){
                        cout<<"UNRESOLVED d="<<d<<" kernel="<<ki<<" singles="<<s
                            <<" doubles="<<z<<" x="<<problem.x<<" upper="<<problem.k
                            <<" adjacency-masks:";
                        for(auto a:g)cout<<" "<<a;
                        cout<<endl;
                    }
                }
                ++done;
            };
            Orbits(k,k.aut[0]).run<true>(d,true,check);
        }
        if(ki==lev[n].size())ck(done==expected);
        cout<<"d="<<d<<" kernels-finished="<<ki<<"/"<<lev[n].size()
            <<" noncopy tested="<<done<<"/"<<expected
            <<" EXACT optima in eighths: 2:"<<hist[2]<<" 4:"<<hist[4]<<" 5:"<<hist[5]
            <<" unresolved="<<issues<<" seconds="<<sec()<<endl;
        if(sec()>252)break;
    }
}
'''
print("Reusable palette verifier B85:",
      base64.b85encode(zlib.compress(solver.encode(),9)).decode(),flush=True)
with tempfile.TemporaryDirectory(prefix="ht27_opt_") as tmp:
    path=Path(tmp)
    (path/"run.cc").write_text(lib+solver+driver)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"run.cc"),
                    "-o",str(path/"run")],check=True)
    subprocess.run([str(path/"run")],check=True,timeout=277)
```
