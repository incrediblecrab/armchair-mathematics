```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess, base64, zlib

ordinary = """c-pm=%XY&s2t;-D{~z6+Shh4U<8;%k5)lFO0Gsjh;h)dngV+%H9_}|UMeyIrjrALtW|42C`ky<v0t9%rGqhCXN`g4DaIACGW+eQLZL}z=s#T=`L<8Xph3%aPZw!ca9m-t*$E&$Q(!B~r@Hz?_D<NthG!acBB-=NxumC9}lGUS`83UbKpLc23pB=N<fg&;4YpC_`qFamZ>ckz<Ijp9pVsWZ$gp_&0U17VuO%v88r?h$n70vs~=-LAe+tlgZZYE)uuuFs{w>E;|h(eJ@jieyS?H2;Z7*UgMJL}yt2JLZUQWYGaSEf^H+Xo{Be(I@Xz{m<B_K{iiTt#U+a&&`XYFzLr8+fIf$v=J0x2tJS?}Nvd$_3~(5C^HW_qzIR*G<lB3nH{DAxtU@kda)n*qz2EY$H<MTs-Zlw1-mbtP8bp<n@E=>fDXG=BM+|ty06GH83t|UEx+u7V7HgSOT@(*(Kx<_dK7A_kO_(mAbm;rZ0fUx29d8g#K8=ak5=fbD8-#CJMVP7=N8X)K^v8X<WT*Vz#BX&p9~A;)=9KfU&Ea#Q8W+M4v{f2YC;C&MoqTU1Ka9K>Cu&l*Hn(hQQnJd2k5Tx_U+(S-B5D8i~uIcy=fHMpXmHt5E9dmR1$yCDoOwcEzb6uc@}X<_{uA1Yr"""
raw=zlib.decompress(base64.b85decode(ordinary))
assert len(raw)==166*25
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,6>;using Bd=array<P,3>;using S=array<unsigned char,64>;
struct H{S s{};int r=0,d=0;};
struct Hash{size_t operator()(const S&s)const{
    uint64_t x=0;for(int i=0;i<25;i++)x=x*113+s[i];return x;
}};
int id(int i,int j){return 5+i*(i+1)/2+j;}
Bd bd(const H&h){
    Bd b{};
    for(int i=5;i>=0;i--){
        if(i<5)b[0][i]=b[0][i+1]+h.s[i];
        b[2][i]=b[0][i];
        for(int j=0;j<=i;j++)if(i+j!=10){int x=h.s[id(i,j)];b[1][j]+=x;b[2][i]+=x;}
    }return b;
}
bool fit(const S&a,const S&b){
    for(int i=0;i<64;i+=8){
        uint64_t u,v;memcpy(&u,&a[i],8);memcpy(&v,&b[i],8);
        constexpr uint64_t hi=0x8080808080808080ULL;
        if((~((v|hi)-u))&hi)return false;
    }return true;
}
void slack(H&h){
    int src[6][6]{},k=25;
    for(int i=0;i<6;i++)for(int j=0;j<=i;j++)if(i+j!=10)src[i][j]=h.s[id(i,j)];
    for(int r=1;r<6;r++){
        for(int s=1;s<=r;s++){if(r+s==10)continue;int n=0;
            for(int i=0;i<r;i++)n+=src[i][s-1];
            for(int i=0;i<=r;i++)n-=src[i][s];
            assert(n>=0&&n<128);h.s[k++]=n;
        }
        for(int s=0;s<r;s++){int n=h.s[r-1]-src[r][s];
            for(int j=0;j<s;j++)n+=src[r-1][j]-src[r][j];
            assert(n>=0&&n<128);h.s[k++]=n;
        }
    }
    assert(k==54);h.d=accumulate(h.s.begin(),h.s.begin()+25,0);
}
struct Node{int l,r,lt=-1,rt=-1;S low;};
struct Tree{
    const vector<H>&h;vector<int> a;vector<Node> t;
    Tree(const vector<H>&v):h(v){a.resize(h.size());iota(a.begin(),a.end(),0);build(0,a.size());}
    int build(int l,int r){
        int n=t.size();Node z{l,r,-1,-1,{}};z.low.fill(127);
        int positive[54]{};
        for(int i=l;i<r;i++){auto&s=h[a[i]].s;
            for(int j=0;j<64;j++)z.low[j]=min(s[j],z.low[j]);
            for(int j=0;j<54;j++)positive[j]+=s[j]!=0;
        }
        t.push_back(z);
        if(r-l<=9)return n;
        int j=0;for(int k=1;k<54;k++)if(abs(2*positive[k]-(r-l))<abs(2*positive[j]-(r-l)))j=k;
        int m;
        if(positive[j]>0&&positive[j]<r-l)
            m=partition(a.begin()+l,a.begin()+r,[&](int i){return h[i].s[j]==0;})-a.begin();
        else {m=(l+r)/2;nth_element(a.begin()+l,a.begin()+m,a.begin()+r,[&](int i,int k){return h[i].d<h[k].d;});}
        int left=build(l,m),right=build(m,r);t[n].lt=left;t[n].rt=right;
        return n;
    }
    bool red(int n,const H&z,int ch,const unordered_set<S,Hash>&old)const{
        auto&v=t[n];if(!fit(v.low,z.s))return false;
        if(v.lt>=0)return red(v.lt,z,ch,old)||red(v.rt,z,ch,old);
        for(int j=v.l;j<v.r;j++){
            auto&x=h[a[j]];
            if(x.d>=z.d||!fit(x.s,z.s))continue;
            if(!__builtin_parity(x.r&ch))return true;
            S y{};for(int k=0;k<64;k++)y[k]=z.s[k]-x.s[k];
            if(!old.count(y))return true;
        }return false;
    }
};
using Clock=chrono::steady_clock;
bool lift(vector<H>&h,int base,int seconds){
    auto start=Clock::now();
    for(auto&x:h){
        Bd b=bd(x);int code=0;
        for(int s=0;s<3;s++)for(int j=0;j<5;j++){
            int t=b[s][j];assert(t%base==0);
            code|=(t/base%2)<<(5*s+j);
        }
        x.r=code;
    }
    for(int step=1;;step++){
        vector<int> f(32768);
        for(auto&x:h)f[x.r]++;
        for(int b=1;b<32768;b*=2)for(int j=0;j<32768;j+=2*b)for(int i=0;i<b;i++){
            int a=f[j+i],c=f[j+i+b];f[j+i]=a+c;f[j+i+b]=a-c;
        }
        // Choose the cheapest of *all* parity characters, not just coordinate rows.
        int N=h.size(),odd=N+1,ch=0;
        for(int i=1;i<32768;i++){int a=(N-f[i])/2;if(a&&a<odd){odd=a;ch=i;}}
        if(!ch)return true;
        long long pairs=1LL*odd*(odd+1)/2;
        if(pairs>80000000LL){cout<<" stopped: next odd pairs="<<pairs<<" current basis="<<N<<endl;return false;}
        vector<int> o;vector<H> next;unordered_set<S,Hash> old,kept;
        old.reserve(2*N);
        for(int i=0;i<N;i++){old.insert(h[i].s);
            if(__builtin_parity(h[i].r&ch))o.push_back(i);else next.push_back(h[i]);}
        Tree tree(h);
        for(int i=0;i<odd;i++){
            if((i%16)==0&&chrono::duration<double>(Clock::now()-start).count()>seconds){
                cout<<" stopped: lift step="<<step<<" row="<<i<<"/"<<odd<<" current basis="<<N<<endl;return false;}
            for(int j=0;j<=i;j++){
                H z;auto&a=h[o[i]],&b=h[o[j]];z.d=a.d+b.d;z.r=a.r^b.r;
                for(int k=0;k<64;k++)z.s[k]=a.s[k]+b.s[k];
                // All entries in this pair fit the seven-bit dominance test.
                for(int k=0;k<64;k++)assert(z.s[k]<128);
                if(kept.count(z.s)||tree.red(0,z,ch,old))continue;
                kept.insert(z.s);next.push_back(z);
            }
        }
        h.swap(next);
    }
}
struct LR{
    Bd b;int row[6][6]{},used[6]{},width[6]{},suf[7]{};vector<S> out;
    void rec(int i,int j,int left,int cap){
        if(out.size()>=4)return;
        if(j>i){
            if(left)return;
            if(i==5){S a{};for(int r=0;r<5;r++)a[r]=b[0][r]-b[0][r+1];
                for(int r=0;r<6;r++)for(int s=0;s<=r;s++)if(r+s!=10)a[id(r,s)]=row[r][s];
                out.push_back(a);return;}
            for(int s=0;s<=i;s++)used[s]+=row[i][s];
            rec(i+1,0,width[i+1],b[0][i]-b[0][i+1]);
            for(int s=0;s<=i;s++)used[s]-=row[i][s];
            return;
        }
        int hi=min({left,cap-width[i]+left,b[1][j]-used[j]});
        if(j)hi=min(hi,used[j-1]-used[j]);
        int lo=max(0,b[1][j]-used[j]-suf[i+1]);
        if(j==i)lo=max(lo,left);
        for(int x=lo;x<=hi;x++){row[i][j]=x;rec(i,j+1,left-x,cap+(i?row[i-1][j]:0));}
    }
    LR(Bd B):b(B){for(int i=5;i>=0;i--){width[i]=b[2][i]-b[0][i];suf[i]=suf[i+1]+width[i];}
        rec(0,0,width[0],width[0]);}
};
void check(vector<H>&h,int q){
    map<Bd,vector<S>> cache;map<int,int> hist,hit;
    int tris=0;for(auto&x:h){auto b=bd(x);for(auto&p:b)for(auto&v:p){assert(v%q==0);v/=q;}
        auto it=cache.find(b);if(it==cache.end())it=cache.emplace(b,LR(b).out).first;
        auto&f=it->second;int n=f.size();assert(n>0);hist[n]++;
        if(n!=3)continue;
        sort(f.begin(),f.end());bool line=true;
        for(int k=0;k<25;k++)line&=(f[0][k]+f[2][k]==2*f[1][k]);if(line)continue;
        tris++;hit[b[2][0]]++;
        bool good=false;
        for(int i=0;i<=q&&!good;i++)for(int j=0;i+j<=q&&!good;j++){
            bool eq=true;for(int k=0;k<25;k++)eq&=(x.s[k]==i*f[0][k]+j*f[1][k]+(q-i-j)*f[2][k]);
            good|=eq;
        }
        if(!good){cout<<"MISS q="<<q<<" partitions ";for(auto&p:b){for(auto t:p)cout<<t<<",";cout<<" ";}
            cout<<" base coordinates and extra:";
            for(auto&v:f){for(int k=0;k<25;k++)cout<<(int)v[k]<<",";cout<<" ";}
            for(int k=0;k<25;k++)cout<<(int)x.s[k]<<",";cout<<endl;exit(0);}
    }
    cout<<" complete q="<<q<<" atoms="<<h.size()<<" boundaries="<<cache.size()
        <<" atom counts H1=1,2,3,>=4: "<<hist[1]<<","<<hist[2]<<","<<hist[3]<<","<<hist[4]
        <<" noncollinear atoms="<<tris<<" by width:";
    for(auto t:hit)cout<<" "<<t.first<<":"<<t.second;cout<<" misses=0"<<endl;
}
int main(int argc,char**argv){
    int mask=atoi(argv[1]),qmax=atoi(argv[2]),seconds=atoi(argv[3]);
    vector<H> h;ifstream f("hb",ios::binary);
    for(int i=0;i<166;i++){H x;f.read((char*)x.s.data(),25);assert(f);slack(x);
        auto b=bd(x);int zero=0;for(int s=0;s<3;s++)for(int j=0;j<5;j++)if(b[s][j]==b[s][j+1])zero|=1<<(5*s+j);
        if(!(mask&~zero))h.push_back(x);
    }
    cout<<"face mask="<<mask<<" ordinary atoms="<<h.size()<<endl;
    for(int q=2;q<=qmax;q*=2){if(!lift(h,q/2,seconds))break;check(h,q);}
}
'''
with TemporaryDirectory(prefix="rank6faces-") as tmp:
    p=Path(tmp)
    (p/"hb").write_bytes(raw)
    (p/"f.cpp").write_text(src)
    subprocess.run([which("c++") or "g++","-O3","-march=native","-std=c++17","f.cpp","-o","f"],cwd=p,check=True)
    # Bits 5*s+j impose equality of parts j+1 and j+2 on partition s.
    small=(1<<0)|(1<<3)|(1<<6)|(1<<13)
    large=small^(1<<3)
    for mask,qmax,seconds in [(small,4,24),(large,2,52),
                              ((1<<1)|(1<<3)|(1<<6)|(1<<13),2,25),
                              ((1<<1)|(1<<6)|(1<<11),2,45),
                              ((1<<0)|(1<<1)|(1<<12),2,30),
                              (0,2,48)]:
        subprocess.run([str(p/"f"),str(mask),str(qmax),str(seconds)],cwd=p,check=True,timeout=seconds*2+10)
```
