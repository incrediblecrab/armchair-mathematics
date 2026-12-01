```python
# Exhaustive, rather than sampled, search: all simple binary rank-five
# matroids are restrictions of PG(4,2). Enumerate point sets up to GL(5,2).
# The compiled inner loop is only for speed. Hashes never certify isomorphism.
import shutil, subprocess, tempfile, pathlib
cc=shutil.which("g++") or shutil.which("clang++")
if not cc:
    print("C++ inner-loop compiler not available")
else:
    src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
const U ALL=~1u;
int pc(U x){return __builtin_popcount(x);}
U bit(int i){return 1u<<i;}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct Obj{U A;array<L,32> col; L hash;};
Obj decorate(U A){
    Obj o;o.A=A;o.col[0]=0;
    for(int i=1;i<32;++i)o.col[i]=1+bool(A&bit(i));
    for(int k=0;k<2;++k){
        auto old=o.col;
        for(int p=1;p<32;++p){
            L h=0;
            for(int i=1;i<32;++i)if(i<(p^i)){
                L l=old[i],r=old[p^i];if(r<l)swap(l,r);
                h+=mix(l+0x9e3779b97f4a7c15ull*r);
            }
            o.col[p]=mix(old[p]+mix(h));
        }
    }
    o.hash=0;for(int p=1;p<32;++p)o.hash+=mix(o.col[p]);return o;
}
struct Match{
    const Obj &a,&b;
    int src[32]={},dst[32]={},base[5]={};U cand[5]={};
    bool rec(int k,U used){
        if(k==5)return true;
        int n=1<<k;
        for(U t=cand[k]&~used;t;t&=t-1){
            int p=__builtin_ctz(t);U next=used;bool ok=true;
            for(int i=0;i<n;++i){
                int y=p^dst[i],x=src[i+n];dst[i+n]=y;next|=bit(y);
                if(a.col[x]!=b.col[y] || bool(a.A&bit(x))!=bool(b.A&bit(y))){ok=false;break;}
            }
            if(ok&&rec(k+1,next))return true;
        }
        return false;
    }
    bool run(){
        U used=1;
        for(int k=0;k<5;++k){
            int best=33;
            for(int p=1;p<32;++p)if(!(used&bit(p))){
                U c=0;for(int i=1;i<32;++i)if(a.col[p]==b.col[i])c|=bit(i);
                if(!c)return false;
                if(pc(c)<best){best=pc(c);base[k]=p;cand[k]=c;}
            }
            int n=1<<k;
            for(int i=0;i<n;++i){src[i+n]=src[i]^base[k];used|=bit(src[i+n]);}
        }
        return rec(0,1);
    }
};
vector<U> sub;vector<vector<int>> hypers,below;vector<int> dimn;
void ambient(){
    unordered_set<U> seen={1};sub={1};
    for(size_t j=0;j<sub.size();++j){
        U W=sub[j];
        for(int p=1;p<32;++p)if(!(W&bit(p))){
            U V=W;for(U t=W;t;t&=t-1)V|=bit(__builtin_ctz(t)^p);
            if(seen.insert(V).second)sub.push_back(V);
        }
    }
    sort(sub.begin(),sub.end(),[](U a,U b){return pc(a)<pc(b);});
    for(int j=0;j<(int)sub.size();++j){
        dimn.push_back(__builtin_ctz(pc(sub[j])));hypers.emplace_back();below.emplace_back();
        for(int i=0;i<j;++i)if(!(sub[i]&~sub[j])){
            below[j].push_back(i);if(dimn[i]+1==dimn[j])hypers[j].push_back(i);
        }
    }
}
long long tested=0, mindisc=0, closestD=0, closestB=1;U closestA=0;
void check(U A){
    const int top=sub.size()-1;
    auto flat=[&](int j){for(int i:hypers[j])if(!(A&sub[j]&~sub[i]))return false;return true;};
    if(!flat(top))return;
    vector<array<int,16>> tab(sub.size());vector<bool> live(sub.size());
    live[0]=true;tab[0][0]=1;
    for(int j=1;j<=top;++j)if((live[j]=flat(j))){
        int w=j==top?0:1<<(dimn[j]-1);
        for(int i:below[j])if(live[i]){
            int bound=i?1<<dimn[i]:1;
            for(int s=0;s<bound;++s)tab[j][w|s]+=tab[i][s];
        }
    }
    auto beta=tab[top];
    for(int i=0;i<4;++i)for(int s=0;s<16;++s)if(s&(1<<i))beta[s]-=beta[s^(1<<i)];
    long long a=beta[15],b=beta[14]+beta[13]+beta[11],c=beta[10];
    long long disc=b*b-4*a*c;
    if(disc<0||a<=0||c<0||b<0){
        cout<<"HIT or invariant failure "<<A<<" gamma "<<a<<" "<<b<<" "<<c<<" disc "<<disc<<endl;exit(0);
    }
    if(!tested || disc<mindisc)mindisc=disc;
    if(!tested || (__int128)disc*closestB<(__int128)closestD*b*b){
        closestD=disc;closestB=b*b;closestA=A;
    }
    ++tested;
}
int main(){
    ambient();vector<Obj> reps={decorate(0)};
    for(int size=0;size<=15;++size){
        for(const auto&o:reps){check(o.A);check(ALL^o.A);}
        cout<<size<<":"<<reps.size()<<" "<<flush;
        if(size==15)break;
        vector<Obj> next;unordered_map<L,vector<int>> buckets;unordered_set<U> done;
        for(const auto&o:reps)for(int p=1;p<32;++p)if(!(o.A&bit(p))){
            U A=o.A|bit(p);if(!done.insert(A).second)continue;
            Obj h=decorate(A);auto& bucket=buckets[h.hash];bool found=false;
            for(int j:bucket){Match match{h,next[j]};if(match.run()){found=true;break;}}
            if(!found){bucket.push_back(next.size());next.push_back(h);}
        }
        reps.swap(next);
    }
    cout<<"\nrank-5 orbits tested "<<tested<<" min Delta "<<mindisc
        <<" min Delta/b^2 "<<closestD<<"/"<<closestB<<" mask "<<closestA<<"\n";
}
'''
    with tempfile.TemporaryDirectory() as d:
        path=pathlib.Path(d)/"rank5.cpp";path.write_text(src)
        exe=path.with_suffix("")
        subprocess.run([cc,"-std=c++17","-O3",str(path),"-o",str(exe)],check=True)
        subprocess.run([str(exe)],check=True,timeout=235)
```
