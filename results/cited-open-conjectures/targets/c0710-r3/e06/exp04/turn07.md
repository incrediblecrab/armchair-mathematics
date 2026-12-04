```python
from itertools import combinations
from functools import reduce
from fractions import Fraction as F
from math import gcd, prod, isqrt
from pathlib import Path
import base64, zlib, tempfile, subprocess, shutil
from sympy import factorint

def unpack(s):
    return int.from_bytes(zlib.decompress(base64.b85decode(s)), "little")

b4=unpack("""c-oay%XLH{2)%M#kR3?{WKIf52`*De(ua!_kdmW59Tk1^VLl?@<%06#U&G}?1^7l5_Xhzbg`moS5}c;(d$vLIH~STrwx?vM@`9Kl+BRu)EUwwO07!-}z5sZtdP#a<dGsay{d!Ciddh362uaDKvkty$iEKG0^#^>8fm-s%^r0F+u>P6EyyJ!qw@{FL+~p&&qpHO=MM<MfJy_nb5NoYF+GTukz#SQfFWi+L?+3a%`iC0426zkM7r=p^8x`v4&eYXoc_kT_J`kRePyiyH72(cKcF*Im$mS}uLbAQZTRe1VSxZZYRSZVG^m!O-luS=8p3KTp2cN&wz4!-;6SLj{bSEA+1G1e#UgEh}Qw;ON?_`^BUo|bGxlDXGPo%dlV+U&trO&MN52+Cs%m""")
b6=unpack("""c-nPRF>b>!3_L2TpadC+zJTr2p+lY^7#-SQv_DaS3?2J~JS9&nNlUUFG=xRjB6&w21#}BwKycUC{gUu=6E6+L?79>T%Mo}7A&!$9vShBV%06{b!#VW)5PClysCIHY;B0Su54>zR*syA-0#7M<%^gXLvr%okruF|tqKj^M2&Qex{3A58ZOXn~iK9Y3gIm|HCPW~uI_>r~bk+W`h@q6BopoKDdEy~9YMK&+?+*>rKm#7keR*|h{fJ@5-0&u_V^QR;S;hy-V-rC6&z>2~{}xGY00v(qlqB{=DAql}rLt|O*~vmR;*Gq-Lb0yp)sv@!qYjVfq4wLfT)<iS?5pa-@(0xK8om""")
def rev(s):
    return tuple(s[-1]-v for v in s[::-1])
def mask(s):
    return sum(1<<v for v in s)
def placements(s):
    for k in range(1,56//s[-1]+1):
        m=mask(k*v for v in s)
        for t in range(57-k*s[-1]):
            yield m<<t
fs=[(0,i,j,k) for k in range(3,57) for i,j in combinations(range(1,k),2)
    if gcd(gcd(i,j),k)==1 and (0,i,j,k)<=rev((0,i,j,k))]
extra={(0,1,31,32),(0,3,37,40),(0,4,41,45),(0,23,24,47),(0,24,29,53),(0,23,31,54)}
fc={m for n,s in enumerate(fs) if b4>>n&1 or s in extra
    for t in (s,rev(s)) for m in placements(t)}
T=(0,1,11,13,30,45)
S=(0,1,11,13,20,29,30,37,45,48,51,52,56)
groups=[((0,0,0),list(placements(T))+list(placements(rev(T))))]
n=0
for c in range(5,57):
    for a,b in combinations(range(1+(c%2==0),c,2),2):
        s=tuple(sorted((c+sg*d)//2 for d in (a,b,c) for sg in (-1,1)))
        if reduce(gcd,s)!=1: continue
        if b6>>n&1 and not any(mask(t) in fc for t in combinations(s,4)):
            groups.append(((a,b,c),list(placements(s))))
        n+=1
assert len(fc)==9119 and n==5632
print("Using reported four-rank totals for the six inferred masks:",
      len(fc),"four placements;",len(groups)-1,"remaining six groups",flush=True)

# A check that does not require the missing 119 five-shape names:
# A five-placement cannot be on that insoluble list if its positive
# realization is exhibited, or if it is literally a five-subset of S.
# Passing this check for all 1287 subsets certifies an actual old survivor.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using I=int64_t;
int ix(M x){return __builtin_ctzll(x);}
int sz(M x){return __builtin_popcountll(x);}
int wt(M x){return 58-(64-__builtin_clzll(x));}
M ban[57][57][57]={},S;
unordered_set<M> soluble;
void buildsol(){
    constexpr int H=2500,Q=32768;
    vector<int> head(Q),nxt(H+1);
    unordered_set<M> patterns,prim;
    for(int q=1;q<=Q;++q){
        fill(head.begin(),head.begin()+q,-1);
        for(int x=H;x>=1;--x){
            int r=x*x%q;
            nxt[x]=head[r];head[r]=x;
            M m=0;
            for(int y=nxt[x];y!=-1 && y*y-x*x<=56*q;y=nxt[y])
                m|=M(1)<<((y*y-x*x)/q);
            if(sz(m)>=4)patterns.insert(m);
        }
    }
    for(M m:patterns)
      for(M a=m;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1)
      for(M c=b&(b-1);c;c&=c-1)for(M d=c&(c-1);d;d&=d-1){
        int i=ix(a),j=ix(b),k=ix(c),l=ix(d),g=gcd(gcd(i,j),gcd(k,l));
        prim.insert(1|(M(1)<<(i/g))|(M(1)<<(j/g))|(M(1)<<(k/g))|(M(1)<<(l/g)));
      }
    for(M m:prim)for(int k=1;k*(57-wt(m))<=56;++k){
        M s=0;for(M a=m;a;a&=a-1)s|=M(1)<<(k*ix(a));
        soluble.insert(s);
    }
    cout<<"Positive-realization witnesses for five shapes: "<<prim.size()
        <<" primitive, "<<soluble.size()<<" translated to start at zero including dilations\n";
}
int proven(M m){
    M starts=(M(1)<<wt(m))-1;
    for(M a=m;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1)
    for(M c=b&(b-1);c;c&=c-1)for(M d=c&(c-1);d;d&=d-1)
    for(M e=d&(d-1);e;e&=e-1){
        M t=(a&-a)|(b&-b)|(c&-c)|(d&-d)|(e&-e);
        if(soluble.count(t>>ix(t)))continue;
        for(M j=starts;j;j&=j-1)if((t<<ix(j))&~S)starts^=j&-j;
        if(!starts)return 0;
    }
    return sz(starts);
}
vector<M> out;
void extend(M s,M pool,int n){
    if(n==1){for(;pool;pool&=pool-1)out.push_back(s|(pool&-pool));return;}
    while(sz(pool)>=n){
        M b=pool&-pool;pool^=b;int v=ix(b);M bad=0;
        for(M p=s;p;p&=p-1)for(M q=p&(p-1);q;q&=q-1)
            bad|=ban[v][ix(p)][ix(q)];
        extend(s|b,pool&~bad,n-1);
    }
}
void seed(M s){
    s|=1;M bad=0;
    for(M p=s;p;p&=p-1)for(M q=p&(p-1);q;q&=q-1)
    for(M t=q&(q-1);t;t&=t-1)bad|=ban[ix(p)][ix(q)][ix(t)];
    if(!(s&bad))extend(s,((M(1)<<57)-1)&~(s|bad),13-sz(s));
}
int main(){
    int nf,ng;cin>>S>>nf>>ng;
    buildsol();
    while(nf--){
        M m;cin>>m;array<int,4>a;
        for(int& i:a){i=ix(m);m&=m-1;}
        do{ban[a[0]][a[1]][a[2]]|=M(1)<<a[3];}while(next_permutation(a.begin(),a.end()));
    }
    vector<array<int,3>> names(ng);
    vector<vector<M>> rows(ng);
    unordered_set<M> tc,u,covered;
    for(int h=0;h<ng;h++){
        int n;for(int& a:names[h])cin>>a;cin>>n;
        out.clear();
        while(n--){M m;cin>>m;seed(m);}
        sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
        if(!h){
            tc.insert(out.begin(),out.end());I all=0,lo=0;
            for(M m:out){all+=wt(m);lo+=proven(m);}
            cout<<"T normalized / translated / certified after old fives: "
                <<tc.size()<<" "<<all<<" "<<lo<<"\n";
            assert(tc.count(S) && proven(S)==1);
        }else for(M m:out)if(!tc.count(m)){rows[h].push_back(m);u.insert(m);}
    }
    I all=0,lo=0;
    for(M m:u){all+=wt(m);lo+=proven(m);}
    cout<<"Symmetric union after all fours and T, normalized / translated / certified after old fives: "
        <<u.size()<<" "<<all<<" "<<lo<<"\n";
    for(int step=0;step<6;++step){
        int best=-1;I bv=0;
        for(int h=1;h<ng;h++){I v=0;for(M m:rows[h])if(!covered.count(m))v+=wt(m);
            if(v>bv){bv=v;best=h;}}
        if(best<0)break;
        I orig=0;
        for(M m:rows[best]){orig+=wt(m);covered.insert(m);}
        auto d=names[best];
        cout<<"Greedy (before unavailable five filters): "<<d[0]<<","<<d[1]<<","<<d[2]
            <<"  marginal="<<bv<<"  standalone="<<orig<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/'count.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3",str(path/'count.cpp'),"-o",str(path/'count')],check=True)
    data=[mask(S),len(fc),len(groups),*fc]
    for h,ms in groups: data.extend((*h,len(ms),*ms))
    subprocess.run([str(path/'count')],input=' '.join(map(str,data)),text=True,check=True)

# Compact, independently reproducible rank and complete-slope certificate
# for the previous highest-priority shape, using the SECOND quotient.
h=(4,22,26)
e=tuple(t*t for t in h)
D=prod(e)
f=tuple(-D//t for t in e)
g=prod(p**(2*(k//2)) for p,k in factorint(gcd(f[1]-f[0],f[2]-f[0])).items())
r=tuple((x-f[0])//g for x in f)
def image(A,B,positive,mods):
    ds=[1]
    for p in factorint(abs(B)): ds += [p*v for v in ds]
    if not positive: ds += [-v for v in ds]
    for p,m in mods:
        sq={i*i%m for i in range(m)}
        def chart(d,e,step):
            return any(((d*x*x+A)*x*x+e)%m in sq for x in range(0,m,step))
        ds=[d for d in ds if chart(d,B//d,1) or chart(B//d,d,p)]
    return sorted(ds)
for j in range(3):
    i,k=[r[j]-t for t in r if t!=r[j]]
    A,B=i+k,i*k
    BB=(i-k)**2
    mods=[(p,256 if p==2 else 81 if p==3 else 125 if p==5 else p*p)
          for p in sorted({2,*factorint(abs(B)*BB)})]
    l=image(A,B,j==0,mods)
    m=image(-2*A,BB,B<0,mods)
    if len(l)*len(m)==4:
        print("Rank certificate h, original X roots, square scale, scaled roots:",
              h,f,g,r)
        print("Translated root index, A,B, dual A,B, tested prime powers, image upper lists:",
              j,A,B,-2*A,BB,[v for p,v in mods],l,m)
        break
else:
    raise ArithmeticError("isogeny certificate did not close")
# R=(0,D) has order three; the tangent doubles to the same X but opposite Y.
ell=F(sum(e),2)
assert ell**2+sum(f)==0
xs={F(0),*map(F,f)}
for t in f:
    xs.add(t+F(prod(t-v for v in f if v!=t),-t))
assert len(xs)==7
def rt(x):
    if x<0:return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None
print("All finite torsion X for h, and open allowable X interval:",
      list(map(str,sorted(xs))),(-D//e[-1],0))
print("Torsion points with z>c:",
      [(str(x),str(rt(-D/x))) for x in sorted(xs) if -F(D,e[-1])<x<0 and rt(-D/x)!=None])
```
