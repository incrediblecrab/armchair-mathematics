```python
import base64, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

packed = r"""c-pO4Ymb{s68-L9L9&Vk20O;DNeu0)8|7-V+R<heWj@?>(1=%TYz!VA<9Iy&?|Z5n4A`F8U1>cUXo~9U>Z((ZruCN~a>Ly7CDRTUaS~+9&8$@;CW*bT6WnDIM{$FaW?m3w7o-cOFmURmAWpNyw;Rhn`fe5{vsRu4(L##sjh}99*OxHcD2QRm!kF&3l(ajRLxaiaJ~LVnn!B0wSvuHZu!!tbo{SU;uO)k~Pb~UB9F60N@so6@UXGjZzVD@jP)QiV1gAEf&7?T-3@$Sf^0bI%6|CR)Gbu~w!@gy-h{ttkO#j-SSYbZ2v<KWZFU3``#EBDRV_7-0B>aeyX0{WA!IPh`zQL(K<3#3~GTpGvv0<yKQqmkSIiNY92^pmvce5=8)P<}-T$$r``wbY36{Zp6!(6sIE7einjjis(d}UP=gP$@u%)XNNS)N2vO=hL4%1BDN-jQDm{z3nJ#b>mRt;aa<pka`eyDn9WFh4SfxX@-`yvUmOEhYw$h258&YmC=sWUNVj{(3F=x;loqsHX?ZIG!1?4<j;tbY?~yW+bXpqq@v7TuyZ_%o{OVbyU}Yd7|0iqvFO<7DTyUSqB)(0IIAPvB;>SNP1)kTXQt`STTF?A?pELy=|T@?;YD+%a4k2+%1F9mm~jIcE9zLO`h3V5J&Q3&+!*QBrDou&yPG=Q52)0-G+mDNT9wzKmZE_CN><@wklx3oOU}<ao5Kj8W(fdU|XBa<!tJjGm;ZFbN+12<&`?<td(~|OC^Wc);zE}7&sO{MFW@n<R!s{xU83y9wqkfu(QE#4;zeu2#w$M;y$pBwap{^BCBS^OsPZiEC~1>OIik6W)6)Ev_GNjJhPZQK~U)ZPNuwrX25Qd9{!LH$TLerx|23`x)vGXXYk8Ma;TEXUz0fB3e*Vq10yNrmX0<?qS%+t`6M}FP^6JRW|E&aD3oQTJoV=jn2z!dg^=xe@@J{N)M)WNzeZ;fwPs{DeXK>Qt{7`$-R+*ixMQ<r&xRefjw42hnwK!M=a8}CQk6OIxIXUguQG$tguxozC)Q(S$1isH^Kh}zRde&)j5BFbP@OmqB`>$bf{9F##!2RTeDNpk($?*4uZibRQroFp;HUh=7|l~wX)i^FLMT<Q>9<IG{$?AZ770KphMi}z)Lt;WDJY9xwrAPiXiS9cH>9Sr=sC=3zVpM>KZCwL;mB_;PCubI_f^UqcnDTU1o2XlZ&-?eP*X$$E(5v@=`ym63qj?2R96y!Kf!X)jeCEdSnNXw@>G4$N$2von@}le3OP2OM0&3{jtyL`*eabroq<DGE}J4qsm54myZt1&^?Y?DXBB8hN>w<xU}H)Zfu*#r?{&?BT3WegflGS}gUE@x>I7s2m5DVv+*I9wjMdaK+haGZof!oVpHy8V$SLR6IaZKGuJ@Bv=HLdJG=W_n#06G)Y>Nb=75U|VgDy9m_lqrhe#v3*@l`<kg0G<YJzAIX?B@4)YGb&*0CB&!WXt~(#FtHo4|x^S(lKw*G=hBpKVe%Ju03FK!YffqE`x}KyHh*?>tb|#QJO$qk;o20KJeEKcsanP1ylly4MrW3)x}M$*`0LC^{~>}8qKFgk23qXUbWyg<$55jrmK`-4`0k?tG2F)*{j!Q|5vf9UG$3_7>`p*Z&;x_17^>>_gV7bcoMRWw`g<jq@BRbRpsj?mYZ|Wib`wjp4pxJh>>EN@~E>{PQBg|la?mEGL}?NQ1v`*uVFnrof)<Ws)a@o2oBBDb{b6eEX&|Ve+ua<<+ZT%e{F3vRApE;1MW>3J=q??c5YPB6;@3ucU9D3b@P>B*s7cliHV>3$s_ta#ehMP13dt%&zoP}IPIyAKaZ}BmWFHX<U#1kHDxIg$;b<3n}{Lr6ScV|x?rABPzsAC9VZgoGI4bf4>k2(>RYI1!Of}ZS>(PxWj^PmBJz0{(m^46oa=px;AN0zygME6?v(4{rx_dQqnpu(;be4UwC*^GXP|!3?JVPXEh8Ip#Z!LWX~hYuc6!?SHq9x0u*Y~$5xfUj_`8k$OQr$Ml{d2)2U}Yom#E<C5rZ{P0T@eF1s(2BP0~s^aCKATq+%J~@83&bzJB}LzrOzC`|r2+U%r0*dwJSP^5{XnqHJ~a+@9?CVxwAl7k)y$5xcyosr)6?tZQ&<W;TA%tDgeayi)Qu@mj6imW5H2#Vv0ZPu1{v+E=y&qL*>#u}KGe9MjIaXyykWEqW5{fCb9A8^f0R?X77}`Xb@`;rY3D1FLMzAugii-`^A7aoV~^h`VtPN6LAW;>_=R%0^*qP_q@5!MRy;>Va7^s!SN5Jo=kGb(9X{)@vMoam+IdMU_LTF^C3fTDo3bshyQ>f$?wf=(iq~MutY$=NpSI_I2I4vJAn6PPfx<N)NGH<@S}*Q0~MUg(|Dg?LwW~UXd4|OF26ED2#b1^tCAL>LUeVc{(eEiWV_>8Fa%K$A%8dcB|RJh11*KB2_9vGW|w`vkwqtsQ$I1UKmqTwhS6gnSi9IwKP>_VcDFb_e!d9^V0-4%@f|PoWgH=MM@9J48=H6xJ&HFUB&>owtMAE$(eh~-Q}$AsBoGnuci4y+kCcD4#lb~W5@DZ{i;SH-4><}U<Ru2Vlgq7!<CPwV@qo%0ZXp(jHhB;Ga14mN>~`mVNf=Wog}!>S0rqn{fgX;c#o3eVZa|cyW(+JJa&-XuB4i27@XO!*qV>6`Dw$W%~mG~t~84U;(YAc=fTRe#%oRC3xE^d2+&RKND8=}8oCU4t36yw=EVTr#HDs6Jf0X;kKb;lBjYNMu-sE+V00`n<L>lCHa@dx{m08;D7y6LMBKF$-40cl%PBAQpU2aQoF`fv8Gr{yvT!wbX(v*rgYo03X3<AGabAF)NyfxS;psHZeB0aKyJ76Er_(6jHB-%w*;yROBnn8PWV2Y-NCS{k-%V?zAxLy~LCX_I07|^8lF$Pc%DzE2lMO!dLE+a2i07|h%-Vb1Do=WXX;98r3(i5wIjAHJFPT)L7Mw$?kry6t=EjRIP3Y2uE=}kXpHWnPR(|ZIkA`o^QJ3jToY@$*4rG8W@J#Ie`8n`rjI4HT3bJ6~1}{(e2SU?}b0_p?@+<!7at|s!Q9zX$IY3#&a4kB;N;+>{IH<TI0#DWJH3q!XmPlH8W}0skJ6ibC{H;l9<5|OqCSs`khzQ*2TV9Bfi1H~1yHZS*z?vI%VLu}3v4~E0VoBm%G5?~wt4Wc|)~wdvoe8E6Pm25n%=PF?Pks{rh$_K!653K~*ouxrG=<d0sO1na7Q(j0q7}~>LAUsdZ;dNW;@7+H|GfKNHkcGBtlw^POS3`$1IBWhir=6^z8UEH<oUVG!XOR$H~7<UZf<W&`VjQd;AS+r`EWDQ$G5kNVmovmQ0NQhzX51<b29"""
src = zlib.decompress(base64.b85decode(packed)).decode()

prune = r'''
using Vec=array<unsigned char,16>;
struct Case {Vec y; U mask;};
int gain[16][16][3],dsH[3]={3,5,15},req[3]={2,4,14};
uint16_t subs[32768][16];
void initgain(){
    int proj[32768][3]{};
    for(int s=1;s<32768;s++){
        int i=__builtin_ctz(s),u=s&(s-1);
        for(int d=0;d<3;d++)proj[s][d]=proj[u][d]|(1<<(i%dsH[d]));
    }
    for(auto &c:gain)for(auto &k:c)for(int &x:k)x=99;
    subs[0][0]=1;
    for(int s=0;s<32768;s++){
        int c=__builtin_popcount(s);
        if(s){
            int i=__builtin_ctz(s),u=s&(s-1); subs[s][0]=1;
            for(int k=1;k<=c;k++){
                unsigned v=subs[u][k-1];
                subs[s][k]=subs[u][k]|(((v<<i)|(v>>(15-i)))&32767);
            }
        }
        for(int k=0;k<=c;k++)for(int d=0;d<3;d++)
            gain[c][k][d]=min(gain[c][k][d],__builtin_popcount(proj[subs[s][k]][d])-1);
    }
}
vector<U> scorehits;
struct Search {
    vector<Case> left;
    int c[16]{},rows=0,cap[17][16][3]{};
    Vec k{};
    void test(){
        size_t keep=0;
        for(auto &v:left){
            int sum=0;for(int i=0;i<16;i++)sum+=k[i]*v.y[i];
            if(sum%15){if(&v!=&left[keep])left[keep]=v;keep++;}
        }
        left.resize(keep);
    }
    void dfs(int i,int remain,int a,int b,int e){
        if(left.empty()||a+cap[i][remain][0]<2||b+cap[i][remain][1]<4||e+cap[i][remain][2]<14)return;
        if(i==rows){if(remain==0)test();return;}
        for(int t=0;t<=min(c[i],remain)&&!left.empty();t++){
            auto &g=gain[c[i]][t];k[i]=t;
            dfs(i+1,remain-t,a+g[0],b+g[1],e+g[2]);
        }
    }
    void run(mt19937 &rng){
        array<int,29> labels{};int n=0;
        for(int i=0;i<rows;i++)for(int t=0;t<c[i];t++)labels[n++]=i;
        if(n!=29)abort();
        for(int i=0;i<=rows;i++)for(int r=0;r<=15;r++)for(int d=0;d<3;d++)cap[i][r][d]=-1000;
        for(int d=0;d<3;d++)cap[rows][0][d]=0;
        for(int i=rows-1;i>=0;i--)for(int r=0;r<=15;r++)for(int t=0;t<=min(r,c[i]);t++)
            for(int d=0;d<3;d++)cap[i][r][d]=max(cap[i][r][d],cap[i+1][r-t][d]+gain[c[i]][t][d]);
        for(int d=0;d<3;d++)if(cap[0][15][d]<req[d])return;
        for(int z=0;z<192&&!left.empty();z++){
            shuffle(labels.begin(),labels.end(),rng);k.fill(0);
            for(int t=0;t<15;t++)k[labels[t]]++;
            int s[3]{};
            for(int i=0;i<rows;i++)for(int d=0;d<3;d++)s[d]+=gain[c[i]][k[i]][d];
            if(s[0]>=2&&s[1]>=4&&s[2]>=14)test();
        }
        dfs(0,15,0,0,0);
    }
};
void horizontal(){
    initgain(); map<U,vector<U>> groups;mt19937 rng(150329);
    for(U mask:scorehits){
        Vec c{};for(int y=0;y<15;y++)c[y]=(mask>>(4*y))&15;
        sort(c.begin(),c.end(),greater<unsigned char>());
        U key=0;for(int i=14;i>=0;i--)key=(key<<4)|c[i];
        groups[key].push_back(mask);
    }
    ll surv=0,peak[16]{},bad[8]{},total=0;
    vector<pair<int,U>> worst;vector<U> samples;
    for(auto &[key,ms]:groups){
        Search s;for(int i=0;i<15;i++)if((s.c[i]=(key>>(4*i))&15))s.rows++;
        s.left.reserve(ms.size());
        for(U mask:ms){
            Vec ys{};int n=0;
            for(int i=0;i<s.rows;){
                int c=s.c[i++];
                for(int y=0;y<15;y++)if(((mask>>(4*y))&15)==unsigned(c))ys[n++]=y;
                while(i<s.rows&&s.c[i]==c)i++;
            }
            if(n!=s.rows)abort();s.left.push_back({ys,mask});
        }
        s.run(rng);int n=s.left.size(),fail=0;
        for(int d=0;d<3;d++)if(s.cap[0][15][d]<req[d])fail|=1<<d;
        bad[fail]+=n;peak[s.c[0]]+=n;surv+=n;total+=ms.size();
        if(n){worst.push_back({n,key});if(samples.size()<16)samples.push_back(s.left[0].mask);}
    }
    cout<<"row-minima: processed "<<total<<" excluded "<<total-surv<<" survivors "<<surv<<"\n";
    cout<<"survivors by maximum row:";for(int c=0;c<16;c++)if(peak[c])cout<<" "<<c<<":"<<peak[c];
    cout<<"\nby impossible length-15 individual gain caps, bits 1,2,4 = d=3,5,15:";
    for(int f=0;f<8;f++)cout<<" "<<f<<":"<<bad[f];
    sort(worst.rbegin(),worst.rend());
    cout<<"\nsurviving partitions "<<worst.size()<<"\nmost frequent (row sizes decreasing):\n";
    for(size_t i=0;i<min(size_t(25),worst.size());i++){
        auto [n,key]=worst[i];cout<<n<<" :";
        for(int j=0;j<15&&((key>>(4*j))&15);j++)cout<<" "<<((key>>(4*j))&15);cout<<"\n";
    }
    cout<<"sample residual profiles (hex packs row y in nibble y):";
    for(U m:samples)cout<<" "<<hex<<m<<dec;cout<<"\n";
}
'''
src = '#include <map>\n#include <random>\n' + src
src = src.replace('void hook(', prune+'\nvoid hook(')
src = src.replace('// HORIZONTAL_HOOK', 'scorehits.push_back(m);')
src = src.replace('// HORIZONTAL_OUTPUT', 'if(done==2080)horizontal();')
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    t=time.monotonic()
    subprocess.run([str(path/"s"),"0","2080","245"],check=True)
    print("Native run seconds:",round(time.monotonic()-t,1))
```
