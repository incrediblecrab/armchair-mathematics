```python
import base64, ctypes as ct, shutil, subprocess, tempfile, zlib
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from pathlib import Path
import numpy as np

def unpack(s, width):
    b = zlib.decompress(base64.b85decode(s))
    assert len(b) % width == 0
    return [int.from_bytes(b[i:i+width],"little") for i in range(0,len(b),width)]

pcodes = unpack(r"""c-kG1O>Y`k6o%y=l0VR8c5Sw4BUMos4i>FLZHa(L5kkt?3=P5fH`s|y<JO6kT}Cp<Q_r11;@Ndqb&+6sV`X7uqf!`TYG$O$MtvVPkM8++-*e9Wsr>7$xwqNZ!a1*!5A=FMxc}+B@CcmwfZU2+Um(jP%hQ)f;ZSv`zRj%*<!86%{?206YYVyAOS%08$@Y)1I#*#oi*t4s)&VUOBa{?go~h;Xkq^}Jl;+k0Ez~0ShCy!_l<&O~n2{%!XHY)g5z2L-&|$8_T<2WP4kMlHI$<5q!dzz}nZt0Wq+FjteTLue)q!%iF}3is@UytXVl^u}3#sB~;b&pxva|ci2WoLKb<emrsSWmf8o8h2^4>!s-WJMb9lfCD%X0(Na+&2zvg&Is@DWs7R9h4rtQ@SIUQNKy$t@Gg)WOt=D+10=S-Cz2eGK~8_i^cCZyoE0tR%-^Y8{j7aSZlWjstVETp7s9!rsE!{euIKWZ<%-%M5p6og5!=B$>-dmys?b-Rvy)9AI!RKX)QOw?wX_-1vbHWHmmMcKk@PuUMmkeFeV?R&Dw&bNp4W!b?`IBp*hum6KJULZ5<rkFAbb<5(Z&(&r|Z38|uRd#r)NMeELFy(G9Jl&Qv>z$RP)s*aDO9WT^@OvhQm^KDQed=5A(E58aGR2W`iT7^OFuXR@Y$N*K_ShcZg<I={Ujln;({C<RAk{QR?CuKU$F)c^fv%w-EtL3zK`yN&(+9=vdMj~q?Yxg#RO}GLi`*%Sz_N@0ibEQ+jYq0w3&fGy4@Hz*3nb!ijJ;I?SlnA}F3f?I%au=XMXs2am^Sa8c3#-p0>%I~)7?2xw$zAOTt978zOW@bRk7kc%k7lo12ehE@P<SXNX;mkdUTZWTrdfmL3z{$JYhc>Iw9#z~nc0g1EsZN9&=;Pn8e$Nhs$eHL0hvv+nST#tWj-orXf|md%tBg_nX&wgrLcygMqiD-8huS(WeR0plLXs$cR)?Za8YKN@S$+E4JyKF87Oy{;L5H6k{xF1K(er-4-2V=n1&s4^o8_=^o6s&ZW+ib#6HB?bT|eBli(s;3@)a_Sy&mY3|0m!lbPkvVr8&0SVi-aMW^bE($9FQ8jV$rELCd^sxhO+j2fmj{DO}v1oO%Trv}I%NK?S2M@th$6GfA-jEj%VpXY_vN9!Xy{6^tTS6_FNVS~GD)nTiS{y9ppT4I@yYKB6WB~e5f?wHBCNpMG4rFyjqY{C_wYH*jGJM4^okYH!*155)<15AU=b5I6yo~Biuo>q7%9APlRV1#yrY(%q<y-(Gr>SOQI;?v?|>eCm`D;KBrnkI1W;GAGkW*ZQ8ZLmm~1Uf6eiws4KB2Hk1EJhZ0H-SyK0wg=Q-rAkpE9?r@m%DSNst5G)^2&J?y^7=-gbhL)92AAC!rJcKhk{-o268zkw^#IlUc;0WL#jjihSjHX4&Mp1cvQW?JMf!OAV;%Dvv>WAP~8HOP4ddE(Y!|A8hwX(;ewV6S{kXAK(#@&aeV;f(x9b5OSq_!A+iv^u%euesg2A=VWY577@AFAs~Hpqh51iaQ=y7BdaPWHY7<-)l^ZT`Z>YXuaSJHtk@La>z*!VL3X{}JAeYIYDip{SeiW)d=s>E611Sy*TR_zdw2dXM#IHdZp6G-y<pFL(5uylDgx5a{)e?}Yjm)4hC=3cSAcxE#Gsw*K3m~njZh#VyLA3Z1Xy>S}oufP-k=M>qMb#S4HT-J$)$j`zJs?@oS1!ntL)N3(WQ`_@CgF(Y5zQl7$`pKZJ~_Wnh>MSlPfPrmUt8J&yh80fDVBg1x=AT_Q_w4<C8S_Jb1$I@xw6QC6r%gwb|U*IwFS6sAit<U6_@Dxd!f1jzSJEkf|CQlZO8&-!QcguHYjX>5|F|4TPdcCYMJI0j!=xK`ndRnK3X4{Pa#GTqlo+Ri}U2rMt`yCcWnAuifCyAuxYp|6rTWXI{j09)B9V1xhHa&rb>W?2D)fkps%2dV*29L24K)YR&n78P|N?YjpD@""",5)
acodes=unpack(r"""c-jroZA?>V9|rK!Lwh>t;q>&Jo|e8*T6$WM8Hz77+oC8!8;yWQESZZR9<v>%E*hI~_&}bR8CO0T5v2_hgNmLeGkXDF2pXelLfK@zjA8qPJjSwNyXfK~N!!dv^IRXUFTebA-T(W(k8@KBoncCmL%NMqic!;);;DH`!3%!nByz#yS31`Dm2I_t<>@-V^408B<@vd*$|LhvmHCCM%9_Qi$^%PRmB+cfQfJ63b4a%_uN*byl~2ui<&2voP6{Lu^pM0;FG-ZvlEjuek~q%sgwDVdIi%aj6Qd@ccxvW}SF=9i{G5+CGVdeu3qGP|(MKFu@)0xc0D1!G37{u{o&b6RMDKSZ;rL!8ipV!Vip1?Pk$7=igiCM<F2N<Z1ef3ucmy7SN8k~7gisjb#3<6s$B8miobXr1iKCV{_RM3?Joe0E&ph_bW6wOn3*OR6<buar>R9J3ZL9T`p04wj_I~Fnb$stBEh69i=qbHD<|%z~+XENjB3y)va1k!TCAb8a;1XPdOQpOJS4|=pJaLs{U0l^x8&{pKi>qGEW>n|rGO8o<8C8BEqpDfVs17V;;3ewwb0z8{^Cjy1LW#O&u|$1fsYLz1BOBEtUv5<Q9Nnl^AK$3n^wmc77biBV6^0)5DALRKsLM<}YJX*q`lzJ`9)ri=F?b9fgU8gbW*5-Efc^#aFQ9(`{R`+nOpbhcnCv-vm{cD>Om6z>F!{xa!{m%xB2Nku8T3fxQ?Epp)=K1-I*CL-iGC9OB>GA8ljtXVzmrMF_cB>TzWGrmZ;#33i`z2E3psKUx!}o>j&(V*tu{xVuFIj{qd6&fG(nF?^VI9nl-7DQTk1R-yt4-Htid~L@Xi{%vj*?1Q5gC(qew5`rztb_Y5bLanxmFJ4f-|c*Pvg6ehvCH=!X~KMR*ZjgcspO^h}qHBE9@{S($0N%wIWOcGNOmHuyYT{!u1eu3rh4kNh4kpZz0TuE>VVd7-a-61m{%D|f8xD{rgqD?eS=2amyH@EAM>kHKT`I6MxI!{hKcJPx0LPrxVO6YvT61UwB-!_)9IJPl8m4?bVRK5N)#4g0KNpEc~W24B>Elv&j3R~EG+zb|TM|5(&2vWwcm=Pv4_jEmB*xTuleUDWI!E=rMgQG?H$;mz=7cr&~i-c0GVGW9VfQvq70zD9Z(nYyBvsYe&@Q7<puqYBY`R730@RX22xYP)<7UVs<i1$Y5ofETEyc9uTY!P3$`mL5ZH?PuxPPL}@RA2+@H)=g*MxoPKnH*Hl2^wtsq-U4rdx4>KAt?*V_r<LfBDTxly68$yO%SiMUy+l8{DAO-5$#fwq(+x41t{al+w#zblHtUw(Zq{YrZPq#8Z`N5ATXb7Xw&)&RjOt!qis}l{sIDOv)zu9}b#0fUa2YPcWw;EN;j#{UGT4*Bo(%S6uqT5(8O$@7XE4uTp20kWd8Yo(cKyM-+x6nacKtPEcyhb`;r;FUPqowfv(&V{pPtswAXCh=KBu3Cr{QUM8lHxy;c0#S9Upt}u8$QbeC#!3c+$r{yzgV1+7s-tjsz?1OR!_et^Emhwll&0@Xso{{C1VizFTFT?^ju?;sv|4<OTbww#c5Piflh!WM_~mrpV^>MfUI18f*E_8tYkJWB-MG_TM%3-_O?2qvDp|s<`Ys73X}f;;afax3xsg)!$*bgLfHDoM5<X$nYe?J-p9wI<1HMnDTG|+QWT~^fDgqir&MmazReV2RW-L$c2!-<{%fg1i42SMegM#kt;++t|2CJbweW8c3FhWa2YPcWw;ENxu*7U?pVh-C+!>O#*kb4$GO?gaqd&C-*A@l8~SO#VFsCE{Dz#~Z&>AW1|6R>SWP)Y2-$1S8N!wvya+GCi|``62rt6BcpcxxTTNYj2-$1y;=`6MzW&Z*{@~rmyg2cgzlID?KIR|Ze+<vSGw=*N1JA%Sd{g^?@mR-zQQ9|P97AsHA27~#4j8dNd>lRwABT^_$Bp=RBmUipe>dXajreyX{vBR~7vV*C5nhBB;X%_`DroAbgQgi|iV2!>`k?9axrFKbe8M#RYr>R57Jf^Z)|L_`+}DKrns8qe?rXw*O}H;yQ>o)Ml~$9cGKB0kYbwJQP30=*g?r&%xEJn)d*MNN5FUgF;X!z?^7FX?^ZEG!^YE_&<`lB<+kkm(X~6vVhfC(08<x!H>X*!UB-^lLj%-?j8!R_B7%b=N4VFBTZ7^6On+z7kv|zc5T=`kBsGkUy!i->v&I*<;tz@a7Bul<RvK*o%OFJW3Uh5@z5}t%7;YoNBo`k31DR>H=f~Vjq%gLO=D*UOiR=iYLyAkm(g_V4*unujLtQ}2~)xSfsjv)OzC9AJhvUX`B)(R?O%~wRMhv<m4orzdq>m!&iV7`F)0_F>tFJQg^H`+Ryj5hxcqiqD~-)Xe@T8%b$Fl1Xs61zgS^}9nh>z<J9L0ic7_lKRfn;SZ9=juCcc_iD=X^U*?gtyplZfLQet8cOAk!(YYJ+i6A?hcCfWhAjnw6EVS+O2y;`-3*ou9zOQ-$kzcJZM)x8MGH>2JO+=LCmKxpTc|!^C`@yFrTugr<_&ilFq8`pPW_Ckhv$$suRCBtGcv}RTWfYRlcIJ>JZ&n)y_0lz1BCvL+}th1P{SO@DN;ti*OMx!bP}Pm7Y3<{!{2bh5l3MKZX8NRYTiIM@JLs@b4fUBS`;F(&1|*9XQv4a~(L>fpZ-=*MV~#xK}mqRgHU9<6hOcS2gZceKI#+E&MrOUGZ|hx*HMyny)5b&sPs^6P+DRqSL=abdDhXJ4L6jRdl+8N#`<>*p+my-<@<?_avPU+LG`TJOxj|Q}7f#1<%5>@GLwF&%(3L8%ox7kYHWSD%SNaGEB0rPd;E>?qH*98A<GFbgkdr=(6r<bUkQmga_aOcmN)N2jBs?2p8cZT!f2o5iY?cxCEEr5?pfKP@ciLXK?NroO=f6p24|iT<NJX*SX}FtNW)h*E3}9$(ZZJFJtf(_zHXlz5-u?ueiFjftm^`P?N6+)EuG%HSJ8G=CwXhgMWmJa1k!TMYvcqv@PoHXo|Z1JEHCpq<?4B?Q4y?Zzu`jAVCPtDnj@c872wglMe{thB6Ef!^7|}JPZ%Rufwmyufwmyufwkk>8Urux#Sz6`=>X;Gi2_`8{xz+Z-oB?$b*t<""",4)
assert len(pcodes)==642 and len(acodes)==810
aff=[(a,b) for a in (1,5,7,11,13,17) for b in range(18)]
reps=[]; seen=set()
for h in combinations(range(18),8):
    if h not in seen:
        reps.append(h)
        seen.update(tuple(sorted((a*y+b)%18 for y in h)) for a,b in aff)
jobs=defaultdict(set)
for x in acodes:
    j,rem=divmod(x,1<<20)
    p,a=divmod(rem,2187)
    jobs[j,p].add((0,)+tuple(a//3**i%3 for i in range(7)))

pat=[0,3,3,7,7,31,63,63]
def options(c,b,pure):
    ans=[]
    for a0 in range(min(c,6)+1):
        for a1 in range(min(c-a0,6)+1):
            a=(a0,a1,c-a0-a1)
            if a[2]>6 or (c>=4 and (max(a)==c)!=pure):
                continue
            reach={(0,0)}
            for r,n in enumerate(a):
                for _ in range(n):
                    reach |= {(k+1,(s+r)%3) for k,s in reach}
            if all((k,k*b%3) in reach for k in range(c+1) if pat[c]>>k&1):
                ans.append(a)
    return ans

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include <cassert>
using namespace std;
using I=int64_t;
struct G {I a[3][19][18];};
struct Cell {int y,r,c;};
static int low[7][7][7],h[8],c[8],nvar,order[8],shifted[18][18];
using Row=array<uint8_t,3>;
static Row table[8];
static vector<Row> opts[8];
static vector<Cell> pure;
static uint8_t pre[19][18][3][2][3][6];
static I B[9][19][18],Sy,st[6];
static vector<uint8_t> live;
static int w(int s){return 108*(s%18==0)-36*(s%9==0)-24*(s%6==0)+8*(s%3==0)-3*(s%2==0)+1;}
extern "C" void init(){
    for(int s=0;s<18;s++)for(int t=0;t<18;t++)shifted[s][t]=(s+t)%18;
    for(int d:{2,3,6}){
        for(int c=1;c<=6;c++)for(int k=0;k<=c;k++)low[d][c][k]=d;
        for(int m=1;m<64;m++){
            int c=__builtin_popcount(m);
            unsigned reach[7]={1};
            int n=0;
            for(int x=0;x<6;x++)if(m>>x&1){
                int s=x%d;
                for(int k=++n;k;k--)reach[k]|=((reach[k-1]<<s)|(reach[k-1]>>(d-s)))&((1u<<d)-1);
            }
            for(int k=0;k<=c;k++)low[d][c][k]=min(low[d][c][k],__builtin_popcount(reach[k]));
        }
    }
}
static void prefix(int i,int l,int s,int r,int g2,int g3,int g6){
    if(i==(int)pure.size()){
        auto &v=pre[l][s%18][r%3];
        for(int a=0;a<=min(1,g2);a++)for(int b=0;b<=min(2,g3);b++)
            for(int d=0;d<=min(5,g6);d++)v[a][b][d]=1;
        return;
    }
    Cell z=pure[i];
    for(int k=0;k<=min(18-l,z.c);k++)
        prefix(i+1,l+k,s+k*z.y,r+k*z.r,g2+low[2][z.c][k]-1,g3+low[3][z.c][k]-1,g6+low[6][z.c][k]-1);
}
static bool witness(const vector<Cell>& v,int i,int l,int s,int r,int g2,int g3,int g6){
    if(i==(int)v.size())
        return pre[18-l][(18-s%18)%18][(3-r%3)%3][max(0,1-g2)][max(0,2-g3)][max(0,5-g6)];
    const auto z=v[i];
    for(int k=0;k<=min(18-l,z.c);k++)
        if(witness(v,i+1,l+k,s+k*z.y,r+k*z.r,g2+low[2][z.c][k]-1,g3+low[3][z.c][k]-1,g6+low[6][z.c][k]-1))return true;
    return false;
}
static void add(G& g,int y,int r,int n){
    for(int a=0;a<3;a++){
        auto v=g.a[a];const int* idx=shifted[(y+6*a*r)%18];
        for(int m=0;m<n;m++)for(int j=18;j>0;j--)
            for(int t=0;t<18;t++)v[j][t]+=v[j-1][idx[t]];
    }
}
static void dfs(int depth,const G& g){
    st[0]++;
    I lo=0,hi=0;
    for(int k=0;k<=18;k++)for(int t=0;t<18;t++)if(I b=B[depth][k][t]){
        int j=18-k;
        I f0=g.a[0][j][t]+g.a[1][j][t]+g.a[2][j][t];
        I mn=f0,mx=f0;
        if(k){
            int t1=shifted[6][t],t2=shifted[12][t];
            I f1=g.a[0][j][t]+g.a[1][j][t1]+g.a[2][j][t2];
            I f2=g.a[0][j][t]+g.a[1][j][t2]+g.a[2][j][t1];
            mn=min({mn,f1,f2});mx=max({mx,f1,f2});
        }
        lo+=b*mn;hi+=b*mx;
    }
    if(depth==nvar){assert(lo==hi&&g.a[0][18][0]==Sy);st[2]++;}
    if(lo>0 || hi<3*Sy){if(depth<nvar)st[1]++;return;}
    if(depth==nvar){
        st[3]++;
        if(lo==0||lo==3*Sy)st[4]++;
        vector<Cell> v;
        for(int j=0;j<nvar;j++){
            int i=order[j];
            for(int r=0;r<3;r++)if(table[i][r])v.push_back({h[i],r,table[i][r]});
        }
        if(!witness(v,0,0,0,0,0,0,0)){
            st[5]++;
            for(auto& row:table)live.insert(live.end(),row.begin(),row.end());
        }
        return;
    }
    int i=order[depth];
    for(auto row:opts[i]){
        G next=g;
        for(int r=0;r<3;r++)if(row[r])add(next,h[i],r,row[r]);
        table[i]=row;
        dfs(depth+1,next);
    }
}
extern "C" void run(const uint8_t* H,const uint8_t* C,const uint8_t* lens,const uint8_t* triples,I* out){
    memset(st,0,sizeof st);live.clear();pure.clear();nvar=0;
    G g{};
    for(int a=0;a<3;a++)for(int t=0;t<18;t++)g.a[a][0][t]=w(t);
    G all=g;
    for(int i=0;i<8;i++){
        h[i]=H[i];c[i]=C[i];opts[i].clear();
        for(int j=0;j<lens[i];j++,triples+=3)opts[i].push_back({triples[0],triples[1],triples[2]});
        add(all,h[i],0,c[i]);
        if(lens[i]==1){
            auto row=table[i]=opts[i][0];
            for(int r=0;r<3;r++)if(row[r]){pure.push_back({h[i],r,row[r]});add(g,h[i],r,row[r]);}
        }else order[nvar++]=i;
    }
    Sy=all.a[0][18][0];assert(Sy<=0);
    stable_sort(order,order+nvar,[](int i,int j){return c[i]>c[j];});
    memset(B,0,sizeof B);B[nvar][0][0]=1;
    for(int d=nvar-1;d>=0;d--){
        int i=order[d];memcpy(B[d],B[d+1],sizeof B[d]);
        for(int q=0;q<c[i];q++)for(int k=18;k>0;k--)for(int t=0;t<18;t++)
            B[d][k][(t+h[i])%18]+=B[d][k-1][t];
    }
    memset(pre,0,sizeof pre);
    prefix(0,0,0,0,0,0,0);
    dfs(0,g);
    copy(st,st+6,out);
}
extern "C" void get(uint8_t* out){copy(live.begin(),live.end(),out);}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"q.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",str(p/"q.cpp"),"-o",str(p/"q.so")],check=True)
    lib=ct.CDLL(str(p/"q.so"))
    ptr=lambda dt:np.ctypeslib.ndpointer(dt,flags="C_CONTIGUOUS")
    lib.init.restype=None; lib.init()
    lib.run.argtypes=[ptr(np.uint8)]*4+[ptr(np.int64)]
    lib.run.restype=None
    lib.get.argtypes=[ptr(np.uint8)];lib.get.restype=None
    totals=defaultdict(lambda:np.zeros(8,np.int64)); survivors=set()
    passing=defaultdict(set); surviving=defaultdict(set)
    for (j,pure),bs in sorted(jobs.items()):
        q=pcodes[j];h=reps[q>>24];c=tuple((q>>(3*i))&7 for i in range(8))
        remain=set(bs)
        while remain:
            b=min(remain)
            orb={tuple((sign*b[i]+t*(h[i]-h[0]))%3 for i in range(8)) for sign in (-1,1) for t in range(3)}
            assert orb<=bs
            remain-=orb
            opts=[options(c[i],b[i],bool(pure>>i&1)) for i in range(8)]
            lens=[len(o) for o in opts]
            assert min(lens)>0
            sts=np.zeros(6,np.int64)
            arr=lambda x:np.asarray(x,np.uint8)
            lib.run(arr(h),arr(c),arr(lens),arr([row for o in opts for row in o]),sts)
            totals[max(c)]+=np.r_[1,prod(lens),sts]
            if sts[3]:passing[max(c)].add(j)
            if sts[5]:
                surviving[max(c)].add(j)
                out=np.empty((sts[5],24),np.uint8)
                lib.get(out)
                for table in out:survivors.add(bytes(h)+table.tobytes())
    print("By cap: anchors modulo sign/shear, possible refinements, nodes, internal prunes, exact leaves visited, triple passes, boundary passes, no cell witness:")
    for m in sorted(totals):print(m,totals[m].tolist(),"profiles passing triple / still live",len(passing[m]),len(surviving[m]))
    data=b"".join(sorted(survivors))
    enc=base64.b85encode(zlib.compress(data,9)).decode()
    print("Distinct live tables",len(survivors),"compressed length",len(enc))
    if len(enc)<=18000:print("TABLES_B85",enc)
    else:print("First tables",[list(a) for a in sorted(survivors)[:4]])
```
