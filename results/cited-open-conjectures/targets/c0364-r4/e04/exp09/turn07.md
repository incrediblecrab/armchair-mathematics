```python
from base64 import b85decode
from zlib import decompress
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess

enc = """c-pm=%XY&s2t;-D{~z6+Shh4U<8;%k5)lFO0Gsjh;h)dngV+%H9_}|UMeyIrjrALtW|42C`ky<v0t9%rGqhCXN`g4DaIACGW+eQLZL}z=s#T=`L<8Xph3%aPZw!ca9m-t*$E&$Q(!B~r@Hz?_D<NthG!acBB-=NxumC9}lGUS`83UbKpLc23pB=N<fg&;4YpC_`qFamZ>ckz<Ijp9pVsWZ$gp_&0U17VuO%v88r?h$n70vs~=-LAe+tlgZZYE)uuuFs{w>E;|h(eJ@jieyS?H2;Z7*UgMJL}yt2JLZUQWYGaSEf^H+Xo{Be(I@Xz{m<B_K{iiTt#U+a&&`XYFzLr8+fIf$v=J0x2tJS?}Nvd$_3~(5C^HW_qzIR*G<lB3nH{DAxtU@kda)n*qz2EY$H<MTs-Zlw1-mbtP8bp<n@E=>fDXG=BM+|ty06GH83t|UEx+u7V7HgSOT@(*(Kx<_dK7A_kO_(mAbm;rZ0fUx29d8g#K8=ak5=fbD8-#CJMVP7=N8X)K^v8X<WT*Vz#BX&p9~A;)=9KfU&Ea#Q8W+M4v{f2YC;C&MoqTU1Ka9K>Cu&l*Hn(hQQnJd2k5Tx_U+(S-B5D8i~uIcy=fHMpXmHt5E9dmR1$yCDoOwcEzb6uc@}X<_{uA1Yr"""
raw=decompress(b85decode(enc))
assert len(raw)==4150
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Face=array<U,3>;
using X=array<int,54>;
using Dir=array<int,10>;
using P=array<int,6>;
using Bd=array<P,3>;
using Clock=chrono::steady_clock;
auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int pc(U t){return __builtin_popcountll(t);}
int bit(U t){return __builtin_ctzll(t);}
int id(int i,int j){return 5+i*(i+1)/2+j;}
int get(const X&x,int r,int s){return s>r||r+s==10?0:x[id(r,s)];}
void slack(X&x){
    int k=25;
    for(int r=1;r<6;r++){
        for(int s=1;s<=r;s++){if(r+s==10)continue;int n=0;
            for(int i=0;i<r;i++)n+=get(x,i,s-1);
            for(int i=0;i<=r;i++)n-=get(x,i,s);
            x[k++]=n;
        }
        for(int s=0;s<r;s++){int n=x[r-1]-get(x,r,s);
            for(int j=0;j<s;j++)n+=get(x,r-1,j)-get(x,r,j);
            x[k++]=n;
        }
    }assert(k==54);
}
Bd bd(const X&x){
    Bd b{};for(int i=5;i>=0;i--){
        if(i<5)b[0][i]=b[0][i+1]+x[i];
        b[2][i]=b[0][i];
        for(int j=0;j<=i;j++){int t=get(x,i,j);b[1][j]+=t;b[2][i]+=t;}
    }return b;
}
X H[166];int code[166];U pos[166];Face zero[54]{},all{};Dir T[54]{};
int fullcode(const X&x){
    auto b=bd(x);int c=0;
    for(int s=0;s<3;s++)for(int j=0;j<5;j++)c|=(b[s][j]&1)<<(s*5+j);
    int k=15;
    for(int r=2;r<=5;r++)for(int s=1;s<r;s++){
        int n=0;for(int i=0;i<r;i++){n+=b[0][i];for(int j=0;j<s;j++)n+=get(x,i,j);}
        c|=(n&1)<<k++;
    }return c;
}
struct FH{size_t operator()(const Face&f)const{return f[0]*1000003ULL^f[1]*1000033ULL^f[2];}};
vector<int> members(Face f){
    vector<int>I;for(int k=0;k<3;k++)for(U s=f[k];s;s&=s-1)I.push_back(64*k+bit(s));return I;
}
constexpr int prime=65521;
int invs[prime];
struct Basis{
    Dir piv[10]{};int n=0;
    bool insert(Dir a){
        for(int i=0;i<10;i++){
            int t=(a[i]%prime+prime)%prime;if(!t)continue;
            if(!piv[i][i]){
                for(int j=i;j<10;j++)piv[i][j]=(int64_t(a[j])*invs[t])%prime;
                n++;return true;
            }
            for(int j=i;j<10;j++)a[j]=(a[j]-int64_t(t)*piv[i][j])%prime;
        }return false;
    }
};
U allowed;
int target;
vector<U> clauses;
unordered_set<Face,FH> seen,vertices;
long long visits=0;
bool stopped=false;
void dfs(Face f){
    if(stopped||!seen.insert(f).second)return;
    if((++visits%1024)==0&&sec()>115){stopped=true;return;}
    int piv[25]{};U positive=0;
    for(int w=0;w<3;w++)for(U s=f[w];s;s&=s-1){
        int j=w*64+bit(s),a=code[j];positive|=pos[j];
        while(a){int k=31-__builtin_clz(a);if(!piv[k]){piv[k]=a;break;}a^=piv[k];}
    }
    for(int a=target;a;){int k=31-__builtin_clz(a);if(!piv[k])return;a^=piv[k];}
    // An active set pinning a vertex must hit every clause: each is
    // the set of parity-eligible slacks moved by a kernel direction.
    U active=allowed&~positive,branch=0;
    for(U c:clauses)if(!(c&active)){branch=c;break;}
    if(!branch){
        Basis b;
        for(U s=active;s;s&=s-1)b.insert(T[bit(s)]);
        if(b.n==10){vertices.insert(f);return;}
        for(U s=allowed;s&&b.n<9;s&=s-1)b.insert(T[bit(s)]);
        assert(b.n==9);
        for(U s=allowed;s;s&=s-1){Basis c=b;if(c.insert(T[bit(s)]))branch|=s&-s;}
        assert(branch&&!(branch&active));
    }
    for(U s=branch;s;s&=s-1){
        auto z=zero[bit(s)];Face g{};for(int w=0;w<3;w++)g[w]=f[w]&z[w];dfs(g);
    }
}
struct LR{
    Bd b;int row[6][6]{},used[6]{},width[6]{},suf[7]{};vector<X> out;
    void rec(int i,int j,int left,int cap){
        if(out.size()>=4)return;
        if(j>i){
            if(left)return;
            if(i==5){X x{};for(int r=0;r<5;r++)x[r]=b[0][r]-b[0][r+1];
                for(int r=0;r<6;r++)for(int s=0;s<=r;s++)if(r+s!=10)x[id(r,s)]=row[r][s];
                slack(x);out.push_back(x);return;}
            for(int s=0;s<=i;s++)used[s]+=row[i][s];
            rec(i+1,0,width[i+1],b[0][i]-b[0][i+1]);
            for(int s=0;s<=i;s++)used[s]-=row[i][s];return;
        }
        int hi=min({left,cap-width[i]+left,b[1][j]-used[j]});
        if(j)hi=min(hi,used[j-1]-used[j]);
        int lo=max(0,b[1][j]-used[j]-suf[i+1]);if(j==i)lo=max(lo,left);
        for(int x=lo;x<=hi;x++){row[i][j]=x;rec(i,j+1,left-x,cap+(i?row[i-1][j]:0));}
    }
    LR(Bd B):b(B){for(int i=5;i>=0;i--){width[i]=b[2][i]-b[0][i];suf[i]=suf[i+1]+width[i];}
        rec(0,0,width[0],width[0]);}
};
set<X> tested;map<int,int> degs;long long atomtests=0;int collinear=0;
void test(const X&z){
    ++atomtests;int c=fullcode(z);assert(!(c&32767));
    if(!c||!tested.insert(z).second)return;
    auto b=bd(z);for(auto&p:b)for(auto&t:p){assert(t%2==0);t/=2;}
    auto v=LR(b).out;degs[v.size()]++;
    if(v.size()==3){
        sort(v.begin(),v.end());bool line=true;
        for(int j=0;j<25;j++)line&=v[0][j]+v[2][j]==2*v[1][j];
        if(line){collinear++;return;}
        for(int i=0;i<3;i++)for(int k=i;k<3;k++){
            bool equal=true;for(int j=0;j<25;j++)equal&=z[j]==v[i][j]+v[k][j];assert(!equal);
        }
        cout<<"COUNTEREXAMPLE q=2 (six distinct sums plus fractional vertex), b=";
        for(auto p:b){for(int x:p)cout<<x<<",";cout<<" ";}
        v.push_back(z);cout<<" base then extra, 5 lambda gaps then row counts omit a66:";
        for(auto&a:v){for(int j=0;j<25;j++)cout<<a[j]<<",";cout<<" ";}cout<<endl;exit(0);
    }
    assert(v.size()>=3);
}
bool computeHB(Face f){
    auto I=members(f);if(I.size()>62)return false;
    // At parity two a generating set consists of doubles and binary
    // boundary-matroid circuits. Reduce it to the true Hilbert basis
    // by exact slack domination; only do this on projection-injective faces.
    int p[15]{};U rep[15]{};vector<U> ker;
    for(int i=0;i<(int)I.size();i++){
        int a=code[I[i]]&32767;U r=U(1)<<i;
        while(a){int j=31-__builtin_clz(a);if(!p[j]){p[j]=a;rep[j]=r;break;}a^=p[j];r^=rep[j];}
        if(!a)ker.push_back(r);
    }
    if(ker.size()>22)return false;
    set<pair<int,X>> candidates;
    auto push=[&](X z){candidates.emplace(accumulate(z.begin(),z.begin()+25,0),z);};
    for(int i:I){X x=H[i];for(int&t:x)t*=2;push(x);}
    U s=0;
    for(U k=1;k<(U(1)<<ker.size());k++){
        if((k%16384)==0&&sec()>240)return false;
        s^=ker[bit(k)];if(pc(s)>16)continue;
        int piv[15]{},nullity=0;
        for(U a=s;a&&nullity<2;a&=a-1){
            int t=code[I[bit(a)]]&32767;
            while(t){int j=31-__builtin_clz(t);if(!piv[j]){piv[j]=t;break;}t^=piv[j];}
            if(!t)nullity++;
        }
        if(nullity!=1)continue;
        X x{};for(U a=s;a;a&=a-1){auto&h=H[I[bit(a)]];for(int j=0;j<54;j++)x[j]+=h[j];}
        push(x);
    }
    vector<X> hb;
    for(auto&kv:candidates){auto&x=kv.second;bool red=false;
        for(auto&y:hb){int i=0;while(i<54&&y[i]<=x[i])i++;if(i==54){red=true;break;}}
        if(!red){hb.push_back(x);test(x);}
    }return true;
}
int main(){
    invs[1]=1;for(int i=2;i<prime;i++)invs[i]=prime-int64_t(prime/i)*invs[prime%i]%prime;
    ifstream in("hb",ios::binary);
    for(int i=0;i<166;i++){for(int j=0;j<25;j++)H[i][j]=(unsigned char)in.get();slack(H[i]);code[i]=fullcode(H[i]);
        all[i/64]|=U(1)<<(i%64);
        for(int j=0;j<54;j++){assert(H[i][j]>=0);if(H[i][j])pos[i]|=U(1)<<j;else zero[j][i/64]|=U(1)<<(i%64);}
    }
    int t=0;
    for(int r=2;r<=5;r++)for(int s=1;s<r;s++,t++){
        // Difference of a unit interior hive height into LR row counts.
        auto h=[&](int i,int j){return int(i==r&&min(i,j)==s);};
        X x{};for(int i=1;i<=6;i++)for(int j=1;j<=i;j++)if(i+j!=12)
            x[id(i-1,j-1)]=h(i,j)-h(i-1,j)-h(i,j-1)+h(i-1,j-1);
        slack(x);assert(fullcode(x)==(1<<(15+t)));
        for(int j=0;j<54;j++)T[j][t]=x[j];
    }
    // Hadamard: every order <=10 minor has absolute value <65521,
    // so the rank calls over F_65521 compute rational rank exactly.
    int parity[54]{};for(int j=0;j<54;j++){
        int norm=0;for(int k=0;k<10;k++){norm+=T[j][k]*T[j][k];parity[j]|=(T[j][k]&1)<<k;}
        assert(norm<=8);
    }
    vector<U> dirs;for(int i=1;i<59049;i++){
        int m=i;Dir d;for(int&y:d){y=m%3-1;m/=3;}
        if(find_if(d.begin(),d.end(),[](int y){return y!=0;})==d.end())continue;
        U z=0;for(int j=0;j<54;j++)if(inner_product(d.begin(),d.end(),T[j].begin(),0))z|=U(1)<<j;
        dirs.push_back(z);
    }
    sort(dirs.begin(),dirs.end());dirs.erase(unique(dirs.begin(),dirs.end()),dirs.end());
    int possible=0,done=0;vector<pair<int,U>> patterns;
    for(int v=1;v<1024;v++){
        U E=0;Basis b;for(int j=0;j<54;j++)if(parity[j]&&!__builtin_parity(v&parity[j])){E|=U(1)<<j;b.insert(T[j]);}
        if(b.n==10){possible++;patterns.push_back({v,E});}
    }
    cout<<"vertex-eligible nonzero interior parity patterns="<<possible<<"/1023"<<endl;
    sort(patterns.begin(),patterns.end(),[](auto a,auto b){return make_pair(pc(a.second),a.first)<make_pair(pc(b.second),b.first);});
    for(auto pe:patterns){
        target=pe.first<<15;allowed=pe.second;vector<U> ds;for(U d:dirs)ds.push_back(d&allowed);
        sort(ds.begin(),ds.end(),[](U a,U b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});assert(ds[0]);
        clauses.clear();for(U d:ds){
            bool redundant=false;for(U c:clauses)if(!(c&~d)){redundant=true;break;}
            if(!redundant){clauses.push_back(d);if(clauses.size()==80)break;}
        }
        seen.clear();dfs(all);if(stopped)break;done++;
    }
    cout<<"patterns completed="<<done<<"/"<<possible<<" DFS visits="<<visits<<" vertex faces found="<<vertices.size()<<" sec="<<sec()<<endl;
    vector<Face> fs(vertices.begin(),vertices.end());
    auto size=[](Face f){return pc(f[0])+pc(f[1])+pc(f[2]);};
    sort(fs.begin(),fs.end(),[&](Face a,Face b){return size(a)!=size(b)?size(a)>size(b):a<b;});
    vector<Face> covered;int skipped=0,implied=0,processed=0;
    for(auto f:fs){
        if(sec()>245)break;
        bool sub=false;for(auto g:covered)if(!((f[0]&~g[0])|(f[1]&~g[1])|(f[2]&~g[2]))){sub=true;break;}
        processed++;
        if(sub){implied++;continue;}
        if(!computeHB(f)){skipped++;continue;}covered.push_back(f);
    }
    cout<<"faces processed="<<processed<<" HB complete="<<covered.size()<<" included in preceding face="<<implied
        <<" skipped="<<skipped<<" atom occurrences="<<atomtests<<" distinct fractional atoms="<<tested.size()
        <<" H1 capped at 4:";for(auto kv:degs)cout<<" "<<kv.first<<":"<<kv.second;
    cout<<" collinear base3="<<collinear<<" noncollinear misses=0 sec="<<sec()<<endl;
}
'''
with TemporaryDirectory(prefix="vertexhb-") as tmp:
    p=Path(tmp)
    (p/"hb").write_bytes(raw)
    (p/"v.cpp").write_text(src)
    subprocess.run([which("c++") or "g++","-O3","-mpopcnt","-std=c++17","v.cpp","-o","v"],cwd=p,check=True)
    subprocess.run([str(p/"v")],cwd=p,check=True,timeout=265)
```
