```python
import base64, ctypes as ct, shutil, subprocess, tempfile, zlib
from collections import Counter
from itertools import combinations
from pathlib import Path
import numpy as np

enc = r"""c-kG1O>Y`k6o%y=l0VR8c5Sw4BUMos4i>FLZHa(L5kkt?3=P5fH`s|y<JO6kT}Cp<Q_r11;@Ndqb&+6sV`X7uqf!`TYG$O$MtvVPkM8++-*e9Wsr>7$xwqNZ!a1*!5A=FMxc}+B@CcmwfZU2+Um(jP%hQ)f;ZSv`zRj%*<!86%{?206YYVyAOS%08$@Y)1I#*#oi*t4s)&VUOBa{?go~h;Xkq^}Jl;+k0Ez~0ShCy!_l<&O~n2{%!XHY)g5z2L-&|$8_T<2WP4kMlHI$<5q!dzz}nZt0Wq+FjteTLue)q!%iF}3is@UytXVl^u}3#sB~;b&pxva|ci2WoLKb<emrsSWmf8o8h2^4>!s-WJMb9lfCD%X0(Na+&2zvg&Is@DWs7R9h4rtQ@SIUQNKy$t@Gg)WOt=D+10=S-Cz2eGK~8_i^cCZyoE0tR%-^Y8{j7aSZlWjstVETp7s9!rsE!{euIKWZ<%-%M5p6og5!=B$>-dmys?b-Rvy)9AI!RKX)QOw?wX_-1vbHWHmmMcKk@PuUMmkeFeV?R&Dw&bNp4W!b?`IBp*hum6KJULZ5<rkFAbb<5(Z&(&r|Z38|uRd#r)NMeELFy(G9Jl&Qv>z$RP)s*aDO9WT^@OvhQm^KDQed=5A(E58aGR2W`iT7^OFuXR@Y$N*K_ShcZg<I={Ujln;({C<RAk{QR?CuKU$F)c^fv%w-EtL3zK`yN&(+9=vdMj~q?Yxg#RO}GLi`*%Sz_N@0ibEQ+jYq0w3&fGy4@Hz*3nb!ijJ;I?SlnA}F3f?I%au=XMXs2am^Sa8c3#-p0>%I~)7?2xw$zAOTt978zOW@bRk7kc%k7lo12ehE@P<SXNX;mkdUTZWTrdfmL3z{$JYhc>Iw9#z~nc0g1EsZN9&=;Pn8e$Nhs$eHL0hvv+nST#tWj-orXf|md%tBg_nX&wgrLcygMqiD-8huS(WeR0plLXs$cR)?Za8YKN@S$+E4JyKF87Oy{;L5H6k{xF1K(er-4-2V=n1&s4^o8_=^o6s&ZW+ib#6HB?bT|eBli(s;3@)a_Sy&mY3|0m!lbPkvVr8&0SVi-aMW^bE($9FQ8jV$rELCd^sxhO+j2fmj{DO}v1oO%Trv}I%NK?S2M@th$6GfA-jEj%VpXY_vN9!Xy{6^tTS6_FNVS~GD)nTiS{y9ppT4I@yYKB6WB~e5f?wHBCNpMG4rFyjqY{C_wYH*jGJM4^okYH!*155)<15AU=b5I6yo~Biuo>q7%9APlRV1#yrY(%q<y-(Gr>SOQI;?v?|>eCm`D;KBrnkI1W;GAGkW*ZQ8ZLmm~1Uf6eiws4KB2Hk1EJhZ0H-SyK0wg=Q-rAkpE9?r@m%DSNst5G)^2&J?y^7=-gbhL)92AAC!rJcKhk{-o268zkw^#IlUc;0WL#jjihSjHX4&Mp1cvQW?JMf!OAV;%Dvv>WAP~8HOP4ddE(Y!|A8hwX(;ewV6S{kXAK(#@&aeV;f(x9b5OSq_!A+iv^u%euesg2A=VWY577@AFAs~Hpqh51iaQ=y7BdaPWHY7<-)l^ZT`Z>YXuaSJHtk@La>z*!VL3X{}JAeYIYDip{SeiW)d=s>E611Sy*TR_zdw2dXM#IHdZp6G-y<pFL(5uylDgx5a{)e?}Yjm)4hC=3cSAcxE#Gsw*K3m~njZh#VyLA3Z1Xy>S}oufP-k=M>qMb#S4HT-J$)$j`zJs?@oS1!ntL)N3(WQ`_@CgF(Y5zQl7$`pKZJ~_Wnh>MSlPfPrmUt8J&yh80fDVBg1x=AT_Q_w4<C8S_Jb1$I@xw6QC6r%gwb|U*IwFS6sAit<U6_@Dxd!f1jzSJEkf|CQlZO8&-!QcguHYjX>5|F|4TPdcCYMJI0j!=xK`ndRnK3X4{Pa#GTqlo+Ri}U2rMt`yCcWnAuifCyAuxYp|6rTWXI{j09)B9V1xhHa&rb>W?2D)fkps%2dV*29L24K)YR&n78P|N?YjpD@"""
raw=zlib.decompress(base64.b85decode(enc))
assert len(raw)==642*5
aff=[(a,b) for a in (1,5,7,11,13,17) for b in range(18)]
seen=set(); reps=[]
for h in combinations(range(18),8):
    if h not in seen:
        reps.append(h)
        seen.update(tuple(sorted((a*y+b)%18 for y in h)) for a,b in aff)
profiles=[]
for j in range(0,len(raw),5):
    q=int.from_bytes(raw[j:j+5],"little")
    h=reps[q>>24]; c=tuple((q>>(3*i))&7 for i in range(8))
    assert sum(c)==37
    profiles.append((h,c))
assert len(set(profiles))==642

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
struct Occ {int active,bad,a; bool lift;array<uint8_t,8> k;};
static int L[19][8][8], P[7][7][7], pat[]={0,3,3,7,7,31,63,63}, pos[]={0,1,3,9,27,81,243,729};
static array<U,35> ortho[2187];
static int pc(unsigned x){return __builtin_popcount(x);}
static void mins(int n,int d,int *flat,int dim){
    for(int c=1;c<dim;c++)for(int k=0;k<=c;k++)flat[c*dim+k]=d;
    for(unsigned m=1;m<(1u<<n);m++){
        int c=pc(m);if(c>=dim)continue;
        int cnt=0;unsigned r[8]={1};
        for(int x=0;x<n;x++)if(m>>x&1){
            int s=x%d;
            for(int k=++cnt;k;k--)r[k]|=((r[k-1]<<s)|(r[k-1]>>(d-s)))&((1u<<d)-1);
        }
        for(int k=0;k<=c;k++)flat[c*dim+k]=min(flat[c*dim+k],pc(r[k]));
    }
}
extern "C" void init(){
    for(int d:{9,18})mins(18,d,&L[d][0][0],8);
    for(int d:{2,3,6})mins(6,d,&P[d][0][0],7);
    for(int i=0;i<2187;i++)for(int j=0;j<2187;j++){
        int s=0;for(int a=i,b=j;a&&b;a/=3,b/=3)s+=(a%3)*(b%3);
        if(s%3==0)ortho[i][j/64]|=U(1)<<(j%64);
    }
}
static void gen(const uint8_t*h,const uint8_t*c,int j,int rem,int sum,
                int g9,int g18,Occ& q,vector<Occ>& out){
    if(j==8){
        if(rem||sum%18)return;
        q.lift=g9>=8&&g18>=17; q.active=q.bad=q.a=0;
        for(int i=0;i<8;i++){
            int k=q.k[i];
            if(c[i]>=4&&k&&k<c[i])q.active|=1<<i;
            if(!(pat[c[i]]>>k&1))q.bad|=1<<i;
            q.a+=pos[i]*(k%3);
        }
        out.push_back(q);return;
    }
    for(int k=0;k<=min(rem,(int)c[j]);k++){
        q.k[j]=k;
        gen(h,c,j+1,rem-k,sum+h[j]*k,g9+L[9][c[j]][k]-1,g18+L[18][c[j]][k]-1,q,out);
    }
}
extern "C" int run(const uint8_t*h,const uint8_t*c,uint32_t*out){
    int dense=0,can=0,n=0;
    for(int i=0;i<8;i++)if(c[i]>=4){dense|=1<<i;if(c[i]<=6)can|=1<<i;}
    vector<Occ> v;Occ q{};
    gen(h,c,0,18,0,0,0,q,v);
    // The all-mixed case was excluded for every input in the preceding run.
    for(int p=can;p;p=(p-1)&can){
        array<U,35> left;left.fill(~U(0));left.back()=(U(1)<<(2187%64))-1;
        for(auto& o:v){
            int act=o.active&p;
            if(!act)continue;
            bool lifts=o.lift;
            if(!lifts){
                // If pure rows give all of 3C18, the only remaining condition is mod 3.
                lifts=true;
                for(int d:{2,3,6}){
                    int g=0;
                    for(int t=act;t;t&=t-1){
                        int i=__builtin_ctz(t);
                        g+=P[d][c[i]][o.k[i]]-1;
                    }
                    if(g<d-1){lifts=false;break;}
                }
            }
            if(!lifts)continue;
            if(pc(o.active&~p)>=2){left.fill(0);break;}
            if(o.bad&~p)continue;
            U any=0;const auto&m=ortho[o.a];
            for(int i=0;i<35;i++)any|=(left[i]&=~m[i]);
            if(!any)break;
        }
        for(int i=0;i<2187;i++)if(left[i/64]>>(i%64)&1)out[n++]=p*2187+i;
    }
    return n;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",str(p/"s.cpp"),"-o",str(p/"s.so")],check=True)
    lib=ct.CDLL(str(p/"s.so"))
    ptr=lambda dt:np.ctypeslib.ndpointer(dt,flags="C_CONTIGUOUS")
    lib.init.restype=None; lib.init()
    lib.run.argtypes=[ptr(np.uint8),ptr(np.uint8),ptr(np.uint32)]
    out=np.empty(256*2187,np.uint32)
    cs=Counter(); masks=Counter(); labs=Counter(); ex=[]; live=[]
    for j,(h,c) in enumerate(profiles):
        n=lib.run(np.array(h,np.uint8),np.array(c,np.uint8),out)
        if not n:continue
        cs[max(c)]+=1
        for pm in np.unique(out[:n]//2187):
            typ=(max(c),sum(x>=4 for x in c)-int(pm).bit_count())
            masks[typ]+=1
            labs[typ]+=np.sum(out[:n]//2187==pm)
        if len(ex)<4:ex.append((h,c,n,tuple(map(int,divmod(int(out[0]),2187)))))
        live.extend((j,int(x)) for x in out[:n])
    print("Profiles left by maximum:",dict(cs))
    print("Live purity masks by (max row, mixed dense rows):",dict(masks))
    print("Live normalized anchor assignments:",dict(labs))
    print("Examples (heights, sizes, assignment count, first (pure mask, base-3 label code)):",ex)
    data=b"".join(((j<<20)|x).to_bytes(4,"little") for j,x in live)
    store=base64.b85encode(zlib.compress(data,9)).decode()
    print("Assignments",len(live),"compressed characters",len(store))
    if len(store)<=14000:print("ANCHORS_B85",store)
```
