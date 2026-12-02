```python
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, json, shutil, subprocess, zlib

def unpack(s):
    return zlib.decompress(base64.b85decode(s))

# Budget ledgers from turn 3 and exact common-axis profile catalogs from turn 4.
ledger = {
5:"c-pN{K@Pwm2m|^5pC>|VXSVFJCek8URI^AJvC^TbBwM~B%D~-`Z4CvkxCiw<MY6V`P_exxW=K(^qfKsdwDIA`9<n(1ePzG`4}nn62Pi^dayR}E=3B?PSgqrW9_)UCeN->Q76Xd",
4:"c-rMtTMol82;*`8J8$D*oJ7+qbwAUP8XE!xLMr0!vWcIz)9I#oiJ2~zRcCGZFnycZ+G$fjhv*S+y*Ug>-m$4!&<hj=riv0BqUnR~StSLuNP+IR=St~^H%p{qs0bnfxpbUHoOVyxoTHKCLcZuj1sH35Ql_#<Sp|6;df$CwQRQ+JJ=IO$70^$QG;eZ-HWTY{<*fR7;BA{R39yo}8-%IPA7Tfcc!c|(3k{0~XR?xj=VCnEA8hdp8RP*h<qHk",
3:"c-rk&QL@7z2o!SvJ2zGo7FV10<MmA^&Qx|Of+0X#%2DV#7W!|kBP=1>S(i1)BXca*?jVv>NdYtvhq8~M!!k3+j)ePB9mgE%Dzcl%XK!UZ=~k5#Km!@jfXFhi<zc}ibKH^1=$*O=WIzMm1)RSa=~PN{A@Mt-y!K^ICm{nGzyS2P<BpmPm$~SBIwzz%-@5DOMk#d#OK9?zQVVrePtg+pyWvR2+)^QAx&aj4&)z8tof4Sij!f#*DcZgPXrK#;GpU&j3x6Hjbk8juJJO6v8sw2V?x@MSOZI#Qqhvq>PjPN4kjIixlXX8o>X{ls+cK)^+?^`H9i_9AA&*7Q<<Oe|;EdlNo}i^1s1{B<fyG75UV2N)us?I(6_ba+ZXI)#&gHD$>*BJPH4mHhJbinV<{v}O9Cy@Y-ShtiD1MDVV{xNN>YmA(x5K^e^&34t`W9)%>n7)8{pGOUj(f1a`|tnNOf3XfN<kE~`MnH$BS25^1Jg|;dj"
}
catalog = {
5:"c-oCqS+c|+2)qy<LC5VZsoeh>PaA_vjCmDGKpJQm=RD7o$z60BoEGN~r*{;K@}dG1+av32OlbjWLDIaWg)t2f_Iw)#5#zl*+;`3JQu8Bitm|Lv>WClk_)qvQvLF^FPvEP&n~Pgd*kE6wI>!^SzN^dHgf<1|P2(ACpxe+(pC!E=u}7cmm1jlli5>9|l16bjHRQ+u9w?Lp+Hf^h%1tCT&CN2#C8?ZgPVFFysy(<htCv~^r!71+^;w|5oOy&Hgi7~>(|C^ymE#^~WX8j?-kYtMPJAtyqa)3ACs>>A8Tz-Vq`aIIdaj`u4!_>rpb<#(II{6Hj+2_9HNrr7+JEkqUppl+V8inB_(d#m{a4qm56?F76x*$7i|R3vd`nK^XvdU4xE&@c?IhKrAUQ}ViW0J&1K;33;gMC@>AUXNQZVw8j_djZZESW&",
4:"c-o~@QMQC22;C4LVG6VsPy64-L$qcrHJf*a12kMNdd*^t5y9^eo%z+g2UZ`<Q}*SdJTZs{T$d6t$1P~o<fIHn8H_R*rDQUy$Sg>c(<7aUJCb!UhJPDyr=u?+>Qz&dl&_@RShXh3ktL33UBV}&m#g?Xh|4M_wxl%S)n@3}439R$pUv>o{JWUV!7@^DZp2-wIfbro{2aWGlg24dtfqVHulnR4eRB<`T(h_bS>;hy9v^mfAFA7U-n}_a>3{RO()4&54Rmi9Y1D_y6MQ7;2sfmy2<;VL0nHrX0_e;znJ)z{5gDAqv`m0LCD{bFl4(H^7{KMSKTJykXs{*yp}<Xl36J0wpj1q>IZ?Oof6gqasQ",
3:"c-ozlOA>@23`8%K1>w`gvryju8WRFIDy5FINty!Fk1i~w6sE9J@m2#Rt<h?ttQD;$inYOZkXsYm<KS$`f&1FGz9f=5jlpd!!w(Vch>F;R_svLxuV1U$xT0}I<HF394qP~Lp>s*+k~0?u7yjg$^4f?n5n<^dt^@Kr5E&qH39=7J9&p}r$d}{Z{?2#=AkW6vHu*7bc^$XxQ&y3Gi9284H_!JyJJ+#}^q(M*zHs7o{Q!g*+S>"
}

def budgets(lo, r, room=36):
    if not r:
        yield ()
        return
    for d in range(lo, room//r+1):
        for tail in budgets(d, r-1, room-d):
            yield (d,)+tail

src = r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,11>;
struct P {int n,f,cost; Row u;};
vector<P> freep;
vector<vector<P>> cats;
vector<const P*> opt[12];
int k,r,E,D[12],capn[12],mx[12],sel[12],other[12][12][11],K[37][37];

void parts(int n,int left,int j,int hi,Row &u){
    if(!left){freep.push_back({n,j,0,u});return;}
    if(j==k)return;
    for(int a=min(hi,left);a && left-a<=(k-j-1)*a;--a){
        u[j]=a;parts(n,left-a,j+1,a,u);u[j]=0;
    }
}

bool dfs(int i,int left,int w,Row L,int mode){
    if(i==r)return !left;
    int start=(i && D[i]==D[i-1])?sel[i-1]:0;
    for(int a=start;a<(int)opt[i].size();++a){
        const P &U=*opt[i][a];
        int n=U.n, rem=left-n;
        if(rem<r-i-1 || n+D[i]+w>36+k)continue;
        int nw=max(w,n+D[i]),space=0;
        for(int j=i+1;j<r;++j){
            int c=min(mx[j],36+k-nw-D[j]);
            if(D[j]==D[i])c=min(c,n);
            if(c<1){space=-1;break;}
            space+=c;
        }
        if(rem>space)continue;
        bool ok=true;
        Row T=L;
        for(int j=0;ok && j<i;++j){
            const P &V=*opt[j][sel[j]];
            for(int s=0;ok && s<U.f;++s)for(int t=0;t<V.f;++t){
                int m=s+t;
                int b=K[U.u[s]][V.u[t]]-(mode==1?r-2:other[i][j][m]);
                if((m+1)*b>E){ok=false;break;}
                if(mode==3)T[m]=max(T[m],b);
            }
        }
        if(!ok)continue;
        if(mode==3){
            int z=0;
            for(int m=2*k-2;m>=0;--m){
                if(m<2*k-2)T[m]=max(T[m],T[m+1]);
                z+=T[m];
            }
            if(z>E)continue;
        }
        sel[i]=a;
        if(dfs(i+1,rem,nw,T,mode))return true;
    }
    return false;
}

// 0: common-axis population bound fails; 1: population bound passes
// but no joint tuple; 2: one joint tuple exists. d>8 stays unrestricted.
int test(int cat,int mode){
    int total=0;
    for(int i=0;i<r;++i){
        auto &v=opt[i];v.clear();
        const auto &src=(cat<0 || D[i]>8)?freep:cats[cat];
        for(const P &U:src){
            if(U.cost>D[i] || U.n>capn[i] || U.f>D[i]-k+1)continue;
            int z=0;
            for(int s=0;s<U.f;++s)z+=max(0,U.u[s]-(r-2));
            if(z<=E)v.push_back(&U);
        }
        if(v.empty())return 0;
        total+=(mx[i]=v.front()->n);
    }
    if(total<37-k)return 0;
    return dfs(0,37-k,0,Row{},mode)?2:1;
}

int main(){
    int nc,nb;
    if(scanf("%d%d%d",&k,&nc,&nb)!=3)return 1;
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b){
        K[a][b]=36;
        for(int q=1;q<=36;++q)if(36%q==0)
            K[a][b]=min(K[a][b],q*((a+q-1)/q+(b+q-1)/q-1));
    }
    Row u{};
    for(int n=37-k;n;--n)parts(n,n,0,n,u);
    cats.resize(nc);
    for(auto &cat:cats){
        int num;if(scanf("%d",&num)!=1)return 2;
        for(int j=0;j<num;++j){
            unsigned long long key;int d;
            if(scanf("%llu%d",&key,&d)!=2)return 3;
            P U{0,0,d,{}};
            while(key){int a=key&63;U.u[U.f++]=a;U.n+=a;key>>=6;}
            cat.push_back(U);
        }
        sort(cat.begin(),cat.end(),[](const P &a,const P &b){
            return a.n!=b.n?a.n>b.n:a.u>b.u;});
    }
    for(int rep=0;rep<nb;++rep){
        int pre;if(scanf("%d%d",&pre,&r)!=2)return 4;
        E=36;
        for(int i=0;i<r;++i){if(scanf("%d",D+i)!=1)return 5;E-=D[i];}
        for(int i=0;i<r;++i){
            capn[i]=min(36-k-D[i],E+(r-2)*min(k,D[i]-k+1));
            if(D[i]==k)capn[i]=min(capn[i],gcd(k-1,36));
            for(int j=0;j<i;++j)for(int m=0;m<2*k-1;++m){
                int x=0;
                for(int l=0;l<r;++l)x+=(l!=i && l!=j && D[l]>=m+1);
                other[i][j][m]=x;
            }
        }
        int stage=pre,mask=0;
        if(pre==2){
            if(test(-1,1)!=2)stage=2;
            else if(test(-1,2)!=2)stage=3;
            else stage=4;
        }else if(pre==3){
            stage=5;
            for(int c=0;c<nc;++c){
                int z=test(c,3);
                stage=max(stage,5+z);
                if(z==2)mask|=1<<c;
            }
        }
        printf("%d %d\n",stage,mask);
    }
}
"""
with TemporaryDirectory() as td:
    exe = str(Path(td)/"common")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   text=True,input=src,check=True)
    for k in (5,4,3):
        cats, mapping = json.loads(unpack(catalog[k]))
        ds = [D for r in range(4,36//k+1) for D in budgets(k,r)]
        pre = unpack(ledger[k])
        assert len(pre)==len(ds) and max(mapping)<len(cats)<31
        cmd = [f"{k} {len(cats)} {len(ds)}"]
        for cat in cats:
            cmd.append(" ".join([str(len(cat))]+[f"{u} {d}" for u,d in cat]))
        cmd += [f"{t} {len(D)} "+" ".join(map(str,D)) for D,t in zip(ds,pre)]
        out = subprocess.check_output([exe],input="\n".join(cmd)+"\n",text=True)
        results = [tuple(map(int,l.split())) for l in out.splitlines()]
        assert len(results)==len(ds)
        stages = bytes(s for s,_ in results)
        print("k",k,"first failure counts in order: arithmetic, old rectangle,"
              " fixed-source, internal-aware rectangle, layer sum, common-axis total"
              " (including fixed-source), joint profile+layer, survived:",
              [stages.count(i) for i in range(8)])
        print("r : old+source / internal-aware / layers / common-axis through d=8")
        for r in sorted(set(map(len,ds))):
            a=[s for D,s in zip(ds,stages) if len(D)==r]
            print(r,[sum(x>=t for x in a) for t in (3,4,5,7)])
        live = [(D,m) for D,(s,m) in zip(ds,results) if s==7]
        print("live budgets",len(live),"live (budget,axis orbit) pairs",
              sum(sum((m>>c)&1 for c in mapping) for D,m in live))
        print("by unresolved budgets >8:",
              sorted(Counter(tuple(d for d in D if d>8) for D,m in live).items()))
        if len(live)<=30:
            print("live (D, catalog bitmask)",live)
        def pack(obj):
            return base64.b85encode(zlib.compress(obj,9)).decode()
        print("first-failure ledger",pack(stages))
        print("live (D,catalog bitmask) JSON",pack(json.dumps(live,separators=(",",":")).encode()),
              flush=True)
```
