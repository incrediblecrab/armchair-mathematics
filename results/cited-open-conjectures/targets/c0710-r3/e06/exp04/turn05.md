```python
from itertools import combinations
from functools import reduce
from math import gcd
import base64, zlib, tempfile, pathlib, subprocess, shutil, ctypes.util

def unpack(s):
    return int.from_bytes(zlib.decompress(base64.b85decode(s.encode())), 'little')

fourbits=unpack("""c-oay%XLH{2)%M#kR3?{WKIf52`*De(ua!_kdmW59Tk1^VLl?@<%06#U&G}?1^7l5_Xhzbg`moS5}c;(d$vLIH~STrwx?vM@`9Kl+BRu)EUwwO07!-}z5sZtdP#a<dGsay{d!Ciddh362uaDKvkty$iEKG0^#^>8fm-s%^r0F+u>P6EyyJ!qw@{FL+~p&&qpHO=MM<MfJy_nb5NoYF+GTukz#SQfFWi+L?+3a%`iC0426zkM7r=p^8x`v4&eYXoc_kT_J`kRePyiyH72(cKcF*Im$mS}uLbAQZTRe1VSxZZYRSZVG^m!O-luS=8p3KTp2cN&wz4!-;6SLj{bSEA+1G1e#UgEh}Qw;ON?_`^BUo|bGxlDXGPo%dlV+U&trO&MN52+Cs%m""")
sixbits=unpack("""c-nPRF>b>!3_L2TpadC+zJTr2p+lY^7#-SQv_DaS3?2J~JS9&nNlUUFG=xRjB6&w21#}BwKycUC{gUu=6E6+L?79>T%Mo}7A&!$9vShBV%06{b!#VW)5PClysCIHY;B0Su54>zR*syA-0#7M<%^gXLvr%okruF|tqKj^M2&Qex{3A58ZOXn~iK9Y3gIm|HCPW~uI_>r~bk+W`h@q6BopoKDdEy~9YMK&+?+*>rKm#7keR*|h{fJ@5-0&u_V^QR;S;hy-V-rC6&z>2~{}xGY00v(qlqB{=DAql}rLt|O*~vmR;*Gq-Lb0yp)sv@!qYjVfq4wLfT)<iS?5pa-@(0xK8om""")
def rev(s):
    return tuple(s[-1]-t for t in s[::-1])
def placements(s):
    for k in range(1,56//s[-1]+1):
        m=sum(1<<(k*i) for i in s)
        for b in range(57-k*s[-1]):
            yield m<<b

fs=[(0,i,j,k) for k in range(3,57) for i,j in combinations(range(1,k),2)
    if gcd(gcd(i,j),k)==1 and (0,i,j,k)<=rev((0,i,j,k))]
fc=sorted({m for n,s in enumerate(fs) if fourbits>>n&1
           for f in (s,rev(s)) for m in placements(f)})
T=(0,1,11,13,30,45)
groups=[((0,0,0),sorted(set(placements(T))|set(placements(rev(T)))))]
n=0
for c in range(5,57):
    for a,b in combinations(range(1+(c%2==0),c,2),2):
        s=tuple(sorted((c+sg*d)//2 for d in (a,b,c) for sg in (-1,1)))
        if reduce(gcd,s)!=1: continue
        if sixbits>>n&1: groups.append(((a,b,c),list(placements(s))))
        n+=1
assert (len(fs),len(fc),n,len(groups),sum(len(ms) for _,ms in groups))==(11986,9048,5632,225,2595)
print("Optional local arithmetic backends:",shutil.which("gp"),ctypes.util.find_library("pari"),shutil.which("sage"),flush=True)

# Enumerate only 13-sets containing a particular cut, not all C(57,13).
# Normalize each set to contain 0, and weight it by its number of translates.
# Data are sorted and uniqued within each group before intersections are taken.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using I=int64_t;
M ban[57][57][57]={};
int idx(M m){return __builtin_ctzll(m);}
int sizeM(M m){return __builtin_popcountll(m);}
I wt(M m){return 58-(64-__builtin_clzll(m));}
vector<M> out;
void extend13(M seed,M pool,int left){
    if(left==1){
        for(;pool;pool&=pool-1)out.push_back(seed|(pool&-pool));
        return;
    }
    while(sizeM(pool)>=left){
        M b=pool&-pool;
        int v=idx(b);
        pool^=b;
        M bad=0;
        for(M p=seed;p;p&=p-1){
            auto tab=ban[v][idx(p)];
            for(M q=p&(p-1);q;q&=q-1)bad|=tab[idx(q)];
        }
        extend13(seed|b,pool&~bad,left-1);
    }
}
void run_seed(M s){
    s|=1;
    M bad=0;
    for(M p=s;p;p&=p-1)for(M q=p&(p-1);q;q&=q-1)
        for(M t=q&(q-1);t;t&=t-1)bad|=ban[idx(p)][idx(q)][idx(t)];
    if(!(bad&s))extend13(s,((M(1)<<57)-1)&~(s|bad),13-sizeM(s));
}
int main(){
    int nf,ng; cin>>nf>>ng;
    for(int h=0;h<nf;h++){
        M m;cin>>m;
        int a[4];for(int j=0;j<4;j++){a[j]=idx(m);m&=m-1;}
        do{ban[a[0]][a[1]][a[2]]|=M(1)<<a[3];}while(next_permutation(a,a+4));
    }
    vector<array<int,3>> ds(ng);
    vector<vector<M>> rows(ng);
    vector<I> raw(ng),post(ng);
    for(int h=0;h<ng;h++){
        int n;cin>>ds[h][0]>>ds[h][1]>>ds[h][2]>>n;
        out.clear();
        while(n--){M m;cin>>m;run_seed(m);}
        sort(out.begin(),out.end());
        out.erase(unique(out.begin(),out.end()),out.end());
        for(M m:out)raw[h]+=wt(m);
        if(h){
            for(M m:out)if(!binary_search(rows[0].begin(),rows[0].end(),m)){
                rows[h].push_back(m);post[h]+=wt(m);
            }
        }else rows[0]=out;
    }
    cout<<"T cuts: normalized / all translates newly excluded after 9048 fours: "
        <<rows[0].size()<<" "<<raw[0]<<"\n";
    auto name=[&](int h){cout<<ds[h][0]<<","<<ds[h][1]<<","<<ds[h][2];};
    vector<int> order;for(int i=1;i<ng;i++)order.push_back(i);
    sort(order.begin(),order.end(),[&](int i,int j){return post[i]!=post[j]?post[i]>post[j]:i<j;});
    cout<<"Top post-T groups: d triple | before T | after T | normalized after T\n";
    for(int k=0;k<8;k++){int h=order[k];name(h);cout<<" "<<raw[h]<<" "<<post[h]<<" "<<rows[h].size()<<"\n";}
    unordered_set<M> covered;
    cout<<"Greedy order: d triple | additional translated survivors | cumulative\n";
    I total=0;
    for(int k=0;k<8;k++){
        int best=-1;I bv=0;
        for(int h=1;h<ng;h++){
            I v=0;for(M m:rows[h])if(!covered.count(m))v+=wt(m);
            if(v>bv){bv=v;best=h;}
        }
        if(best<0)break;
        for(M m:rows[best])covered.insert(m);
        total+=bv;name(best);cout<<" "<<bv<<" "<<total<<"\n";
    }
    // Merge sorted rows to get the union and the actual multiplicity distribution.
    using Q=array<M,3>;
    priority_queue<Q,vector<Q>,greater<Q>> pq;
    for(int h=1;h<ng;h++)if(rows[h].size())pq.push(Q{rows[h][0],M(h),0});
    vector<I> hist(ng);I norm=0,all=0;
    while(!pq.empty()){
        M m=pq.top()[0];int multiplicity=0;
        do{
            auto t=pq.top();pq.pop();M h=t[1],j=t[2]+1;
            if(j<rows[h].size())pq.push(Q{rows[h][j],h,j});
            multiplicity++;
        }while(!pq.empty()&&pq.top()[0]==m);
        hist[multiplicity]+=wt(m);norm++;all+=wt(m);
    }
    cout<<"Post-T symmetric union, normalized and translated: "<<norm<<" "<<all<<"\n";
    cout<<"Translated post-T sets by number of different six-shape cuts:";
    for(int i=1;i<ng;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];
    cout<<"\n";
}
'''
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"count.cpp").write_text(src)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc,"C++ compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p/"count.cpp"),"-o",str(p/"count")],check=True)
    data=[str(len(fc)),str(len(groups)),*map(str,fc)]
    for h,ms in groups:
        data.extend(map(str,(*h,len(ms),*ms)))
    subprocess.run([str(p/"count")],input=" ".join(data),text=True,check=True)
print("Exact overlap baseline: 9048 certified four placements and 24 T placements. The six other reported four shapes and the 119 reported five shapes are not assumed reconstructed.")
```
