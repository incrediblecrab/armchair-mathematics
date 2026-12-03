```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, json, shutil, subprocess, zlib

catalogue = r"""c-n24L2uj06~{*uEz!(~D=CUfu{t<Tk*cl_l<I@f6Gh7g*U%b_VHAR~2ieHM=*jITkQ67OZCSA0V4(y(WEVXI=q1f3u!C&i2753TMX^Vtrylze`i8@qc}#o!;s55%oA-t@^SIz;h_UV3&G*G9;}B8?wD%t!ToxOd7FhsQH@B|b51*?HnF`o%b0k`^w-5vugKowqzX2q@MmM;)^*DNZun>eZw@YmejEU|q``y0V(QWc`@|qCCtmbyzP@-jNrB;a4a#N|qvM?H2-8p~jNu-WhddHEJOT?IYSA(!*!-^otW$!F(${-<Tj3ijRuy;kwpn4%zd);llwC79o`V^1#x6oJ;1fU8e#j){ElHK!p7^J8j{Y0|gbp+C*kDw;52%*mz`eH0S`UlDWOS+<?9~PcS&xD?SL@F^(J{b?x62?K_C|z_!RK_X<`Bnx=H@%?r2Z_dJ&}|+l+<+x0Ocux!n}wqMPKT0dHu-ge#il}HZDM3<snwCFeO+m~U4*}Q<SLc!=-3tA#Kwf~(5CBSW8@i(Q?6j%`|mu3>+b!(VGO^0i*c~4kSzg^)xNgR-(qx|2<eVdQpOMlHU`ATumn4WkPRG0oLHG>Ym<m?LFHLsl4q&%#7dRtN~%0pN{w@cJ>P$a>Ko?@A<Gp)mMa_v9?O%1<~2%6O_GBU8z;$87$=9L+`v3n61nQ>q}SKyTRuNzB-%5=&K!FfAeFFBgKcj<mhdm-k6y*jVB>hK4inMr+WUxqM+~j`FU!$DB6V^VN2-L@t1C19;k?$0#Hg<<CdM&VwuP%0?VdtN9etcaYz&w-rsZwrnHai*CW0`WdJ4_nUeuLnRO{bGzChim>~AU0u!MRUc{VDKQz}iNQD08uN(%)EV-I9DnCFW7%EPX(3a(Pdam;bKRgeOcc{zfumFZ|F$(<tS6`0JckSdkLnQXTeLM9QiOe%~kc-{8+zJe=;*az?TJ${(88^`uP*dfM4$Cn7k6I)=0<%-$^tb%88TNxW+*xFae^?C}8jqQrUB0H|Zl{(wI-8Aad3DC(;X-(mJYOJxjk#^+;^d-6`d>do0PwO*v(R<;b-w<D!J@oqS`nC5N^3-X?>H5&inEPT0fFyILuP(2dQ9AA@gv&aTcNwTuVUd0XuKtR$F{AShwS@H)8k@%$$>yZe#EAvZ`|9ov4!cK<q-3C)-&7tTWAhvPu0mo>F&gw0RS0+Y*<g33)YFMxdL<?@j-wYC#}lj;#}m`aqM}%HYY5@Vluu(e`wE5O<R8rBBjMQ07o;&MnkV`i#wV3~7*Dm7`m~HxVxHs*7{ORg1n->UBS87=8QD#Q<jB6OkkDynRg7K8#>WWMH#wi}&hRX}QX45jv605zC_GP&0=75SBeqo%6njHr2deN!T_RtNy9$eAZ|2H*rK{wMsf@j|LC4q=*Te|+WGNVks75e0g{hbm<T11BDGHzBPh;k;{SS%-CQC@d05uA)8eMs{MN#+!jpZoS;mlo?2t}D?vd0~vl4y2cs@eD?Y_`?i4JRQ&b`na2B^ZBpYi&6%xcWaR<|XqlOU(p}9&FJ<ro44Sm@9_#Zmk^ND$MTg-CS~nNALVSWlV~C0gZ*A3VE#3Oi7LP*vX$)t_;I;@{3|3c5CFb+LlBJBcC2yb5djH%^xqNan`CGOO?6Gm?)}Ttzd@8vy)$v#x^mWmg8QDm<_XLneHtbi_x&|AS@DEtKzX*t+n*_5~~W~fVx-3>U^!<I=EExmbMhe#t4a3sHW7KB{5D;-NCB0l)|dxU{@AK$c7~l_Qr8A@>ik{0w;jW2)*;gUUY@=@iiJd?k)!(Firw)ybxzHYaUC4Oe&0bU1{;trBVxXCPpi(FixEn30H9iA6`q9B_|i$qIog03M!0iR8>Jj7zpE{D9>?G5VE4ARBOq?SamFHY)ORV^hTN0J(bvvk+!yEe8jk6e4n5_^~kPc{2<fb$<z=|z2a&sKs74W9EtXHI2<TrG8vuI4Ou~kwxbF<J-pCN<3F;3<8gUOjh!AI=8&uD@CD%a(s+1LUW(AXXWsbJB@Sc!ce(s=bVOCmaa66~J&vlSay5xwXr^>UqRAxZDAha}(VX#bf!6b(kI+0h%qb++bBslLI?}4fPXe{+h+4)cVN9nZ-%`mjPliEGE&*I&1Xn}98e9w2m`-x4+^`8>W|1p;I@Ziz-ALmTSWyE{<geJ*c;33icwU7NbL6k|)kIH^7cs&T6hd-H$8@e$7+Th>-6-SC>eB2IV@tU*rZn#;SMZe;EHqIrh47W7(aKBo*mqQO+R~Nw8NvmG5N@0~^S2V=#zDw#oD|O8Eo`*aym#{VmfASxI}TE<Lf%QKmes~9!pP1IiQb{t2t#);pn+z^xX^boa<vj<uqu(OP(!RHSn(F%aWe1|V}XgP2MljLj_T)6gZvWz?MYDl-Vti@14m)}i$)kHzi8Ch_*Y4cUXG9*_v*kazai@}8aoReXwvruZiS#q<i--C{zB(R&wfLy9K-PHM&YpUD%8Co2)`8zWN))DTt(RJyApX91IW`Z5hW-784{2$&@Z?I$#Ku?md-iqeg%fR+MV@ytUjO^)xUz+7`3zsiXK)V@16NXu%d=dspBVmLts*0fys*C(YsxF7Wno)d5Bs|v4o_x6iZ0DMS)4Tn9N%tK^Q`ZD>f2=<Vb|pqvv;*XUOwe2#px80&BINQE0XF2KgE4yef?hQ_1+*Gy0|N$9sb{2(bJ|Npg6<uq;ruhe=e%D0$V3m^WUqj!$6H0LmqR@zuV^V`k0NRL}li8Yc}PLe}v~SG)n_sNT;BiuZGjtlTh>9q=kZVxPV!LdPdPAHfntu4F$bs{p6!oD(K0F$$-1_oQ)=%>AjfCeqG~Glgs|kYnN4%%Tdyv6;fSmqf^VNih*SpFvG_PW(8@w>?o`_Ba8Q--2fMK15ggK1cS`=`Ydy7<K-`s_}X-*XPKRBauC~Yps>nodjd!<y%i6GfrW>URRhH=h`VXMwg-G%x+l6_XR)OPcu2=AZuqH@+C~Oma&?%)ruZMQ^P#}7t?pt9R"""
raw = zlib.decompress(base64.b85decode(catalogue))
assert len(raw) == 430*15
cores = []
for off in range(0,len(raw),15):
    w = int.from_bytes(raw[off:off+15],"little")
    H = [0]*16
    for j in range(1,16):
        for i in range(j):
            if w >> (j*(j-1)//2+i) & 1:
                H[i] |= 1<<j
                H[j] |= 1<<i
    assert all(r.bit_count()==3 for r in H)
    cores.append(H)

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
using I=long long;
using G=array<int,16>;
using Cut=pair<int,int>;
struct B { U w[4]; };
constexpr int V=65535;
int bit(int x){return 1<<x;}
int lo(int x){return __builtin_ctz(x);}
int pc(int x){return __builtin_popcount(x);}
int rev(int e){return (e%16)*16+e/16;}
G H,sep,f,order;
vector<G> aut;
vector<int> deletions;
vector<Cut> cuts,one[256];
vector<array<U,256>> permit[256];
alignas(32) B tableOK[6561];
U lowhalf[6];
int rankstep[9],pow3[8],P[8],coreid;
unsigned short contrib[8][256][144];
vector<unsigned char> seen;
I nP=0,nrep=0,nconn=0,nconnW=0,nsur=0,nsurW=0,explicitP=0;
I hist[25]{},histW[25]{};
int best=100,bestid=-1,survcores=0;
G bestA,bestH;
int reach(const G&g,int rem,int u){
    int seen=bit(u),todo=seen;
    while(todo){
        int v=lo(todo);todo&=todo-1;
        int n=g[v]&rem&~seen;todo|=n;seen|=n;
    }
    return seen;
}
vector<int> comps(const G&g,int rem){
    vector<int> out;
    while(rem){
        int c=reach(g,rem,lo(rem));out.push_back(c);rem^=c;
    }
    return out;
}
void autom(int i,int rem){
    if(i==16){aut.push_back(f);return;}
    int u=order[i],opt=rem;
    for(int j=0;j<i;j++)if(H[u]&bit(order[j]))opt&=H[f[order[j]]];
    while(opt){int v=lo(opt);opt&=opt-1;f[u]=v;autom(i+1,rem^bit(v));}
}
void prep(){
    sep.fill(0); cuts.clear();aut.clear();
    int done=0;
    for(int i=0;i<16;i++){
        int pick=-1;
        for(int u=0;u<16;u++)if(!(done&bit(u)) &&
            (pick<0||pc(done&H[u])>pc(done&H[pick])))pick=u;
        order[i]=pick;done|=bit(pick);
    }
    autom(0,V);assert(!aut.empty());
    for(int e=0;e<256;e++){one[e].clear();permit[e].clear();}
    for(int s:deletions){
        int rem=V^s;
        auto cs=comps(H,rem);
        for(int m=1;m<(1<<(int)cs.size());m+=2){
            int L=0;for(int j=0;j<(int)cs.size();j++)if(m&bit(j))L|=cs[j];
            int R=rem^L;if(!R)continue;
            cuts.emplace_back(L,R);
            for(int q=L;q;q&=q-1)sep[lo(q)]|=R;
            for(int q=R;q;q&=q-1)sep[lo(q)]|=L;
        }
        for(int u=0;u<16;u++)if(rem&bit(u)){
            for(int q=H[u]&rem;q;q&=q-1){
                int v=lo(q);if(v<=u)continue;
                G g=H;g[u]^=bit(v);g[v]^=bit(u);
                int A=reach(g,rem,u);if(A&bit(v))continue;
                int C=reach(g,rem,v);
                auto extra=comps(g,rem^A^C);
                for(int m=0;m<bit(extra.size());m++){
                    int L=A;for(int j=0;j<(int)extra.size();j++)if(m&bit(j))L|=extra[j];
                    int R=rem^L;
                    // Neither side of a witness for a heavy arc can be a singleton.
                    if(pc(L)==1||pc(R)==1)continue;
                    one[u*16+v].emplace_back(L,R);
                    one[v*16+u].emplace_back(R,L);
                }
            }
        }
    }
    assert(cuts.size()<=144);
    for(int e=0;e<256;e++){
        int u=e/16,v=e%16;
        for(int c=0;c<(int)cuts.size();c++){
            auto [L,R]=cuts[c];
            int t=((L&bit(u))&&(R&bit(v))) ? 1 :
                  ((R&bit(u))&&(L&bit(v))) ? 2 : 0;
            for(int i=0;i<8;i++)contrib[i][e][c]=pow3[i]*t;
        }
        for(int j=0;j<(int)one[e].size();j+=64){
            array<U,256> a{};
            for(int i=j;i<min(j+64,(int)one[e].size());i++){
                auto [L,R]=one[e][i];
                for(int p=0;p<256;p++)
                    if(!(L&bit(p/16))||!(R&bit(p%16)))a[p]|=U(1)<<(i-j);
            }
            permit[e].push_back(a);
        }
    }
    seen.assign(rankstep[8],0);
}
int orbit(){
    int weight=0;
    for(auto& g:aut){
        int partner[16];
        for(int i=0;i<8;i++){
            int u=g[P[i]/16],v=g[P[i]%16];
            partner[u]=v;partner[v]=u;
        }
        int r=0,rem=V;
        for(int i=0;i<7;i++){
            int u=lo(rem),v=partner[u];rem^=bit(u);
            r+=rankstep[7-i]*pc(rem&(bit(v)-1));rem^=bit(v);
        }
        if(!seen[r]){seen[r]=1;weight++;}
    }
    assert(weight>0);return weight;
}
void direct(){
    G g=bestA,t{};
    for(int i=0;i<16;i++)for(int q=g[i];q;q&=q-1)t[lo(q)]|=bit(i);
    for(int i=0;i<16;i++)assert((pc(g[i])==4&&pc(t[i])==3)||(pc(g[i])==3&&pc(t[i])==4));
    for(int s:deletions){
        int rem=V^s,u=lo(rem);
        assert(reach(g,rem,u)==rem&&reach(t,rem,u)==rem);
    }
    printf("BEST core %d; H masks",bestid);for(int x:bestH)printf(" %d",x);
    printf("\nD masks");for(int x:g)printf(" %d",x);
    printf("\nDIRECT dispensable:");
    vector<array<int,4>> witness;int d=0;
    for(int u=0;u<16;u++)for(int q=g[u];q;q&=q-1){
        int v=lo(q);g[u]^=bit(v);bool ok=false;
        for(int s:deletions)if(!(s&(bit(u)|bit(v)))){
            int L=reach(g,V^s,u);
            if(!(L&bit(v))){witness.push_back({u,v,s,L});ok=true;break;}
        }
        g[u]^=bit(v);
        if(!ok){assert(bestH[u]&bit(v));printf(" %d>%d",u,v);d++;}
    }
    printf("\n");assert(d==best&&int(witness.size())+d==56);
    if(!d){printf("CUTS u,v,S,L:");for(auto z:witness)printf(" (%d,%d,%d,%d)",z[0],z[1],z[2],z[3]);puts("");}
}
void heavy(int o,int weight){
    int arc[8],T=0;
    for(int i=0;i<8;i++){arc[i]=o&bit(i)?rev(P[i]):P[i];T|=bit(arc[i]/16);}
    int d=0;
    for(int x=T;x;x&=x-1){
        int u=lo(x);
        for(int q=H[u]&~T;q;q&=q-1){
            int v=lo(q);bool critical=false;
            for(auto& a:permit[u*16+v]){
                if(a[arc[0]]&a[arc[1]]&a[arc[2]]&a[arc[3]]&
                   a[arc[4]]&a[arc[5]]&a[arc[6]]&a[arc[7]]){
                    critical=true;break;
                }
            }
            d+=!critical;
        }
    }
    hist[d]++;histW[d]+=weight;
    if(d<best){
        best=d;bestid=coreid;bestH=bestA=H;
        for(int e:arc)bestA[e/16]|=bit(e%16);
        if(!best){direct();exit(0);}
    }
}
void test(int weight){
    B good;for(U &x:good.w)x=~U(0);
    for(int c=0;c<(int)cuts.size();c++){
        int z=0;for(int i=0;i<8;i++)z+=contrib[i][P[i]][c];
        for(int j=0;j<4;j++)good.w[j]&=tableOK[z].w[j];
        if(!(good.w[0]|good.w[1]|good.w[2]|good.w[3]))return;
    }
    // A feasible orientation loses k-connectivity upon deletion of matching
    // arc i iff reversing i is infeasible: the reverse cannot bypass u->v.
    for(int j=0;j<4;j++){
        U g=good.w[j],a=g&~good.w[j^1]&~good.w[j^2];
        nconn+=__builtin_popcountll(g);nconnW+=I(weight)*__builtin_popcountll(g);
        for(int i=0;i<6&&a;i++){
            int b=bit(i);U m=lowhalf[i];
            a&=~(((g&m)<<b)|((g>>b)&m));
        }
        nsur+=__builtin_popcountll(a);nsurW+=I(weight)*__builtin_popcountll(a);
        while(a){int o=j*64+__builtin_ctzll(a);a&=a-1;heavy(o,weight);}
    }
}
void generate(int rem,int i,int rank){
    if(!rem){
        explicitP++;
        if(seen[rank])return;
        int w=orbit();assert(seen[rank]);nP+=w;nrep++;test(w);return;
    }
    int u=lo(rem);rem^=bit(u);
    for(int q=rem&sep[u];q;q&=q-1){
        int v=lo(q);P[i]=16*u+v;
        generate(rem^bit(v),i+1,rank+rankstep[7-i]*pc(rem&(bit(v)-1)));
    }
}
int main(){
    rankstep[0]=1;for(int i=1;i<=8;i++)rankstep[i]=(2*i-1)*rankstep[i-1];
    pow3[0]=1;for(int i=1;i<8;i++)pow3[i]=pow3[i-1]*3;
    for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(!(j&bit(i)))lowhalf[i]|=U(1)<<j;
    for(int z=0;z<6561;z++){
        int pos=0,neg=0,k=z;
        for(int i=0;i<8;i++,k/=3){
            if(k%3==1)pos|=bit(i);
            if(k%3==2)neg|=bit(i);
        }
        for(int o=0;o<256;o++)
            if(((pos&~o)|(neg&o))&&((neg&~o)|(pos&o)))tableOK[z].w[o/64]|=U(1)<<(o%64);
    }
    for(int s=0;s<=V;s++)if(pc(s)<=2)deletions.push_back(s);
    assert(deletions.size()==137);
    auto start=chrono::steady_clock::now();
    for(coreid=0;scanf("%d",&H[0])==1;coreid++){
        for(int i=1;i<16;i++)assert(scanf("%d",&H[i])==1);
        I before=nsur;prep();generate(V,0,0);assert(nP==explicitP);
        survcores+=nsur>before;
        if(coreid%50==49){
            printf("through %d: matchings %lld, reps %lld, all-eight %lld, min-disp %d\n",
                   coreid+1,nP,nrep,nsur,best);fflush(stdout);
        }
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>251){coreid++;break;}
    }
    printf("cores %d, with survivor %d\n",coreid,survcores);
    printf("one rep per (H,P): pairs %lld connected %lld all-eight %lld\n",nrep,nconn,nsur);
    printf("one labelling per H: pairs %lld connected %lld all-eight %lld\n",nP,nconnW,nsurW);
    printf("dispensable H arcs : rep orientations : orbit-weighted orientations\n");
    for(int i=0;i<=24;i++)if(hist[i])printf("%d %lld %lld\n",i,hist[i],histW[i]);
    if(coreid==430)assert(nP==34036524);
    if(bestid>=0)direct();
}
'''
with TemporaryDirectory() as td:
    src,exe=Path(td)/"test.cpp",Path(td)/"test"
    src.write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",
                    str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="".join(" ".join(map(str,H))+"\n" for H in cores),
                   text=True,check=True,timeout=277)
```
