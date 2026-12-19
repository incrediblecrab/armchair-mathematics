```python
import base64, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

packed = r"""c-pO4Ymb{s68-L9L9&Vk20O;DNeu0)8|7-V+R<heWj@?>(1=%TYz!VA<9Iy&?|Z5n4A`F8U1>cUXo~9U>Z((ZruCN~a>Ly7CDRTUaS~+9&8$@;CW*bT6WnDIM{$FaW?m3w7o-cOFmURmAWpNyw;Rhn`fe5{vsRu4(L##sjh}99*OxHcD2QRm!kF&3l(ajRLxaiaJ~LVnn!B0wSvuHZu!!tbo{SU;uO)k~Pb~UB9F60N@so6@UXGjZzVD@jP)QiV1gAEf&7?T-3@$Sf^0bI%6|CR)Gbu~w!@gy-h{ttkO#j-SSYbZ2v<KWZFU3``#EBDRV_7-0B>aeyX0{WA!IPh`zQL(K<3#3~GTpGvv0<yKQqmkSIiNY92^pmvce5=8)P<}-T$$r``wbY36{Zp6!(6sIE7einjjis(d}UP=gP$@u%)XNNS)N2vO=hL4%1BDN-jQDm{z3nJ#b>mRt;aa<pka`eyDn9WFh4SfxX@-`yvUmOEhYw$h258&YmC=sWUNVj{(3F=x;loqsHX?ZIG!1?4<j;tbY?~yW+bXpqq@v7TuyZ_%o{OVbyU}Yd7|0iqvFO<7DTyUSqB)(0IIAPvB;>SNP1)kTXQt`STTF?A?pELy=|T@?;YD+%a4k2+%1F9mm~jIcE9zLO`h3V5J&Q3&+!*QBrDou&yPG=Q52)0-G+mDNT9wzKmZE_CN><@wklx3oOU}<ao5Kj8W(fdU|XBa<!tJjGm;ZFbN+12<&`?<td(~|OC^Wc);zE}7&sO{MFW@n<R!s{xU83y9wqkfu(QE#4;zeu2#w$M;y$pBwap{^BCBS^OsPZiEC~1>OIik6W)6)Ev_GNjJhPZQK~U)ZPNuwrX25Qd9{!LH$TLerx|23`x)vGXXYk8Ma;TEXUz0fB3e*Vq10yNrmX0<?qS%+t`6M}FP^6JRW|E&aD3oQTJoV=jn2z!dg^=xe@@J{N)M)WNzeZ;fwPs{DeXK>Qt{7`$-R+*ixMQ<r&xRefjw42hnwK!M=a8}CQk6OIxIXUguQG$tguxozC)Q(S$1isH^Kh}zRde&)j5BFbP@OmqB`>$bf{9F##!2RTeDNpk($?*4uZibRQroFp;HUh=7|l~wX)i^FLMT<Q>9<IG{$?AZ770KphMi}z)Lt;WDJY9xwrAPiXiS9cH>9Sr=sC=3zVpM>KZCwL;mB_;PCubI_f^UqcnDTU1o2XlZ&-?eP*X$$E(5v@=`ym63qj?2R96y!Kf!X)jeCEdSnNXw@>G4$N$2von@}le3OP2OM0&3{jtyL`*eabroq<DGE}J4qsm54myZt1&^?Y?DXBB8hN>w<xU}H)Zfu*#r?{&?BT3WegflGS}gUE@x>I7s2m5DVv+*I9wjMdaK+haGZof!oVpHy8V$SLR6IaZKGuJ@Bv=HLdJG=W_n#06G)Y>Nb=75U|VgDy9m_lqrhe#v3*@l`<kg0G<YJzAIX?B@4)YGb&*0CB&!WXt~(#FtHo4|x^S(lKw*G=hBpKVe%Ju03FK!YffqE`x}KyHh*?>tb|#QJO$qk;o20KJeEKcsanP1ylly4MrW3)x}M$*`0LC^{~>}8qKFgk23qXUbWyg<$55jrmK`-4`0k?tG2F)*{j!Q|5vf9UG$3_7>`p*Z&;x_17^>>_gV7bcoMRWw`g<jq@BRbRpsj?mYZ|Wib`wjp4pxJh>>EN@~E>{PQBg|la?mEGL}?NQ1v`*uVFnrof)<Ws)a@o2oBBDb{b6eEX&|Ve+ua<<+ZT%e{F3vRApE;1MW>3J=q??c5YPB6;@3ucU9D3b@P>B*s7cliHV>3$s_ta#ehMP13dt%&zoP}IPIyAKaZ}BmWFHX<U#1kHDxIg$;b<3n}{Lr6ScV|x?rABPzsAC9VZgoGI4bf4>k2(>RYI1!Of}ZS>(PxWj^PmBJz0{(m^46oa=px;AN0zygME6?v(4{rx_dQqnpu(;be4UwC*^GXP|!3?JVPXEh8Ip#Z!LWX~hYuc6!?SHq9x0u*Y~$5xfUj_`8k$OQr$Ml{d2)2U}Yom#E<C5rZ{P0T@eF1s(2BP0~s^aCKATq+%J~@83&bzJB}LzrOzC`|r2+U%r0*dwJSP^5{XnqHJ~a+@9?CVxwAl7k)y$5xcyosr)6?tZQ&<W;TA%tDgeayi)Qu@mj6imW5H2#Vv0ZPu1{v+E=y&qL*>#u}KGe9MjIaXyykWEqW5{fCb9A8^f0R?X77}`Xb@`;rY3D1FLMzAugii-`^A7aoV~^h`VtPN6LAW;>_=R%0^*qP_q@5!MRy;>Va7^s!SN5Jo=kGb(9X{)@vMoam+IdMU_LTF^C3fTDo3bshyQ>f$?wf=(iq~MutY$=NpSI_I2I4vJAn6PPfx<N)NGH<@S}*Q0~MUg(|Dg?LwW~UXd4|OF26ED2#b1^tCAL>LUeVc{(eEiWV_>8Fa%K$A%8dcB|RJh11*KB2_9vGW|w`vkwqtsQ$I1UKmqTwhS6gnSi9IwKP>_VcDFb_e!d9^V0-4%@f|PoWgH=MM@9J48=H6xJ&HFUB&>owtMAE$(eh~-Q}$AsBoGnuci4y+kCcD4#lb~W5@DZ{i;SH-4><}U<Ru2Vlgq7!<CPwV@qo%0ZXp(jHhB;Ga14mN>~`mVNf=Wog}!>S0rqn{fgX;c#o3eVZa|cyW(+JJa&-XuB4i27@XO!*qV>6`Dw$W%~mG~t~84U;(YAc=fTRe#%oRC3xE^d2+&RKND8=}8oCU4t36yw=EVTr#HDs6Jf0X;kKb;lBjYNMu-sE+V00`n<L>lCHa@dx{m08;D7y6LMBKF$-40cl%PBAQpU2aQoF`fv8Gr{yvT!wbX(v*rgYo03X3<AGabAF)NyfxS;psHZeB0aKyJ76Er_(6jHB-%w*;yROBnn8PWV2Y-NCS{k-%V?zAxLy~LCX_I07|^8lF$Pc%DzE2lMO!dLE+a2i07|h%-Vb1Do=WXX;98r3(i5wIjAHJFPT)L7Mw$?kry6t=EjRIP3Y2uE=}kXpHWnPR(|ZIkA`o^QJ3jToY@$*4rG8W@J#Ie`8n`rjI4HT3bJ6~1}{(e2SU?}b0_p?@+<!7at|s!Q9zX$IY3#&a4kB;N;+>{IH<TI0#DWJH3q!XmPlH8W}0skJ6ibC{H;l9<5|OqCSs`khzQ*2TV9Bfi1H~1yHZS*z?vI%VLu}3v4~E0VoBm%G5?~wt4Wc|)~wdvoe8E6Pm25n%=PF?Pks{rh$_K!653K~*ouxrG=<d0sO1na7Q(j0q7}~>LAUsdZ;dNW;@7+H|GfKNHkcGBtlw^POS3`$1IBWhir=6^z8UEH<oUVG!XOR$H~7<UZf<W&`VjQd;AS+r`EWDQ$G5kNVmovmQ0NQhzX51<b29"""
src = zlib.decompress(base64.b85decode(packed)).decode()

refine = r'''
using Vec=array<unsigned char,16>;
using F=uint32_t;
vector<U> hits;
int g5[7][7],g15[7][7],sumsets[8][8];
struct Shape {array<int,3> counts;array<int,7> sums;bool mixed;};
vector<Shape> shapes[7];

void setup(){
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)
        for(int x=0;x<3;x++)for(int y=0;y<3;y++)if((a>>x&1)&&(b>>y&1))
            sumsets[a][b]|=1<<((x+y)%3);
    for(int c=0;c<=6;c++)for(int k=0;k<=c;k++)g5[c][k]=g15[c][k]=99;
    for(int m=0;m<32768;m++){
        int c=__builtin_popcount(m);if(c>6)continue;
        int sets[7]{};sets[0]=1;int n=0;
        for(int i=0;i<15;i++)if(m>>i&1){
            for(int k=++n;k;k--){unsigned b=sets[k-1];sets[k]|=((b<<i)|(b>>(15-i)))&32767;}
        }
        for(int k=0;k<=c;k++){
            int b=sets[k];g15[c][k]=min(g15[c][k],__builtin_popcount(b)-1);
            g5[c][k]=min(g5[c][k],__builtin_popcount((b|(b>>5)|(b>>10))&31)-1);
        }
    }
    for(int c=1;c<=6;c++)for(int a=0;a<=5;a++)for(int b=0;b<=5;b++){
        int d=c-a-b;if(d<0||d>5)continue;
        array<int,3> v={a,b,d};
        if(v<array<int,3>{b,d,a}||v<array<int,3>{d,a,b})continue;
        Shape s{};s.counts=v;s.mixed=a!=c;s.sums[0]=1;int n=0;
        for(int r=0;r<3;r++)for(int j=0;j<v[r];j++)
            for(int k=++n;k;k--)s.sums[k]|=sumsets[s.sums[k-1]][1<<r];
        shapes[c].push_back(s);
    }
    for(auto &v:shapes)stable_sort(v.begin(),v.end(),[](auto &s,auto &t){return s.mixed<t.mixed;});
}

F neg3(F a){return (a<<16)|(a>>16);}
F add3(F a,F b){
    F both=(a|neg3(a))&(b|neg3(b));
    return ((a|b)&~both)|neg3(a&b);
}
F constant(int a){return a==0?0u:a==1?1u<<15:1u<<31;}
struct Lin {
    F piv[15]{};
    int reduce(F &w)const{
        for(;;){
            F v=(w|(w>>16))&32767;
            if(!v)return -1;
            int i=__builtin_ctz(v);
            if(!piv[i]){if(!(w>>i&1))w=neg3(w);return i;}
            w=add3(w,(w>>i&1)?neg3(piv[i]):piv[i]);
        }
    }
    bool eq(F w){int i=reduce(w);if(i<0)return !w;piv[i]=w;return true;}
    bool solve(const vector<F>&neq,size_t j){
        while(j<neq.size()){
            F w=neq[j++];int i=reduce(w);
            if(i<0){if(!w)return false;continue;}
            piv[i]=add3(w,constant(1));bool ok=solve(neq,j);
            if(!ok){piv[i]=add3(w,constant(2));ok=solve(neq,j);}
            piv[i]=0;return ok;
        }
        return true;
    }
};
struct Occ {Vec k;unsigned partial;F w;};
struct Partition{
    int c[16]{},rows=0,rem[17]{};
    vector<Occ> all;
    void gen(int i,int r,int a,int b,Occ &o){
        if(i==rows){if(!r&&a>=4&&b>=14)all.push_back(o);return;}
        for(int k=max(0,r-rem[i+1]);k<=min(r,c[i]);k++){
            o.k[i]=k;
            unsigned h=1u<<i;
            o.partial=(o.partial&~h)|((k>0&&k<c[i])?h:0);
            o.w=(o.w&~(h|(h<<16)))|(k%3==1?h:k%3==2?h<<16:0u);
            gen(i+1,r-k,a+g5[c[i]][k],b+g15[c[i]][k],o);
        }
    }
};
ll leaves=0;
struct Test{
    Partition &p;
    vector<const Occ*> cert;
    array<const Shape*,16> choice{};
    array<vector<const Shape*>,16> opt;
    vector<F> neq;
    unsigned conflict[16]{};
    bool feasible(unsigned mixed){
        leaves++;
        Lin sys;neq.clear();
        for(auto o:cert){
            int s=1;
            for(unsigned m=mixed;m;m&=m-1){
                int i=__builtin_ctz(m);s=sumsets[s][choice[i]->sums[o->k[i]]];
            }
            if(s==7)return false;
            if(!(s&(s-1))){
                // For single residual sum r, require k.z+r != 0.
                neq.push_back(add3(o->w,constant(__builtin_ctz((unsigned)s))));
            }else{
                // For two residual sums, -k.z must be the unique missing residue.
                if(!sys.eq(add3(o->w,constant(__builtin_ctz(unsigned(7^s))))))return false;
            }
        }
        return sys.solve(neq,0);
    }
    bool visit(int i,unsigned mixed){
        if(i==p.rows)return feasible(mixed);
        for(auto t:opt[i]){
            if(t->mixed&&(mixed&conflict[i]))continue;
            choice[i]=t;
            if(visit(i+1,mixed|(unsigned(t->mixed)<<i)))return true;
        }
        return false;
    }
    bool run(){
        int seen[16]{};fill(conflict,conflict+16,0u);
        for(auto o:cert)for(unsigned m=o->partial;m;m&=m-1){
            int i=__builtin_ctz(m);conflict[i]|=o->partial;
            seen[i]|=1<<o->k[i];
        }
        for(int i=0;i<p.rows;i++){
            opt[i].clear();
            for(auto &t:shapes[p.c[i]]){
                bool ok=true;
                for(int k=1;k<p.c[i];k++)if((seen[i]>>k&1)&&t.sums[k]==7)ok=false;
                if(ok)opt[i].push_back(&t);
            }
            if(opt[i].empty())return false;
        }
        return visit(0,0);
    }
};
void horizontal(const char *file){
    setup();map<U,vector<U>> groups;mt19937 rng(154515);
    for(U mask:hits){
        Vec c{};for(int y=0;y<15;y++)c[y]=(mask>>(4*y))&15;
        sort(c.rbegin(),c.rend());U key=0;
        for(int i=14;i>=0;i--)key=(key<<4)|c[i];
        groups[key].push_back(mask);
    }
    if(hits.size()!=38238||groups.size()!=165)abort();
    vector<U> survivors;ll early=0,full=0,pk[7]{},noocc=0;
    vector<pair<int,U>> worst;
    for(auto &[key,ms]:groups){
        Partition p;
        for(int i=0;i<15;i++)if((p.c[i]=(key>>(4*i))&15))p.rows++;
        for(int i=p.rows-1;i>=0;i--)p.rem[i]=p.rem[i+1]+p.c[i];
        Occ o{};p.gen(0,15,0,0,o);shuffle(p.all.begin(),p.all.end(),rng);
        Test t{p};int ns=0;
        for(U mask:ms){
            Vec ys{};int n=0;
            for(int c=6;c>=1;c--)for(int y=0;y<15;y++)if(((mask>>(4*y))&15)==unsigned(c))ys[n++]=y;
            if(n!=p.rows)abort();
            t.cert.clear();size_t i=0;
            auto next=[&](size_t limit){
                for(;i<p.all.size()&&t.cert.size()<limit;i++){
                    auto &o=p.all[i];int h=0;
                    for(int j=0;j<16;j++)h+=ys[j]*o.k[j];
                    if(h%15==0)t.cert.push_back(&o);
                }
            };
            next(192);
            if(!t.run()){early++;continue;}
            if(i<p.all.size()){
                next(size_t(-1));
                if(!t.run()){full++;continue;}
            }
            noocc+=t.cert.empty();survivors.push_back(mask);pk[p.c[0]]++;ns++;
        }
        if(ns)worst.push_back({ns,key});
    }
    cout<<"mod-3 refinement: tested "<<hits.size()<<" excluded first pass "<<early
        <<" excluded exhaustive occupancy pass "<<full<<" survivors "<<survivors.size()
        <<" of which no qualifying occupancy "<<noocc<<" translated-shape systems visited "<<leaves<<"\n";
    cout<<"surviving peaks:";for(int c=0;c<=6;c++)if(pk[c])cout<<" "<<c<<":"<<pk[c];
    sort(worst.rbegin(),worst.rend());
    cout<<"\nsurviving row partitions "<<worst.size()<<"; largest (count:partition)\n";
    for(size_t i=0;i<min(size_t(12),worst.size());i++)cout<<worst[i].first<<":"<<hex<<worst[i].second<<dec<<"\n";
    sort(survivors.begin(),survivors.end());
    FILE *f=fopen(file,"wb");if(!f)abort();
    if(fwrite(survivors.data(),sizeof(U),survivors.size(),f)!=survivors.size()||fclose(f))abort();
}
'''
src = '#include <map>\n#include <random>\n' + src
src = src.replace('void hook(', refine+'\nvoid hook(')
src = src.replace('// HORIZONTAL_HOOK', '''
    if(peak<=6){
        int n6=0;for(int y=0;y<15;y++)n6+=((m>>(4*y))&15)==6;
        if(n6<=1)hits.push_back(m);
    }''')
src = src.replace('// HORIZONTAL_OUTPUT','if(done!=2080)abort();horizontal(argv[4]);')
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    t=time.monotonic()
    subprocess.run([str(p/"s"),"0","2080","200",str(p/"res")],check=True)
    raw=(p/"res").read_bytes()
    print("Elapsed seconds:",round(time.monotonic()-t,1))
    blob=base64.b85encode(zlib.compress(raw,9)).decode()
    if raw and len(blob)<=18000:
        print("Surviving normalized profiles, little-endian uint64, zlib/base85:",blob)
    elif raw:
        print("First survivor masks:",raw[:96].hex(),"; compressed text length:",len(blob))
```
