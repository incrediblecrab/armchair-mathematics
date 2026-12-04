```python
import hashlib, shutil, subprocess, tempfile
from pathlib import Path

# Seed the 333 closure with deeper references before admitting all 127
# columns. The first stages allow three genuine tiers in every row.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef __SSE2__
#include <emmintrin.h>
#endif
using namespace std;
using C=array<int,3>;
using V=array<int8_t,16>;
using F=vector<V>;
using W=vector<uint8_t>;
using Clock=chrono::steady_clock;
bool le(const V&a,const V&b){
#ifdef __SSE2__
    return !_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_loadu_si128((const __m128i*)a.data()),
                                             _mm_loadu_si128((const __m128i*)b.data())));
#else
    return equal(a.begin(),a.end(),b.begin(),less_equal<int>());
#endif
}
struct Page{uint64_t t[63][26]{};};
vector<C> cols,dirs;
vector<array<V,3>> delta;
vector<F> fs;
vector<W> ws;
vector<Page> pages;
vector<int> gens;
map<W,int> wi;
vector<C> perms;
vector<vector<int>> pc;
F nextf(const F&f,int c){
    F y;
    for(auto &x:f)for(auto &d:delta[c]){
        V a;bool ok=true;
        for(int k=0;k<16;k++){
            int v=int(x[k])+d[k];assert(v>=-125);
            if(v>3){ok=false;break;}a[k]=v;
        }
        if(ok)y.push_back(a);
    }
    return y;
}
F minimize(F y){
    sort(y.begin(),y.end());F p;
    for(auto&x:y){
        bool dom=false;for(auto&a:p)if(le(a,x)){dom=true;break;}
        if(!dom)p.push_back(x);
    }
    return p;
}
bool covers(const F&x,int j){
    for(auto&y:fs[j]){
        bool ok=false;for(auto&a:x)if(le(a,y)){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
array<int,63> sig(const F&f){
    array<int,63> s;s.fill(1000);
    for(auto&x:f)for(int j=0;j<63;j++){
        auto d=dirs[j];s[j]=min(s[j],x[d[0]]+x[d[1]]+x[d[2]]);
    }
    return s;
}
int add(W w,F f){
    int j=fs.size();assert(!f.empty()&&!wi.count(w));
    if(j%64==0)pages.emplace_back();
    auto s=sig(f);
    for(int k=0;k<63;k++)for(int h=-16;h<=s[k];h++)
        pages.back().t[k][h+16]|=uint64_t(1)<<(j%64);
    wi[w]=j;ws.push_back(move(w));fs.push_back(move(f));return j;
}
int target(const F&f){
    if(covers(f,0))return 0;
    auto s=sig(f);
    for(int p=0;p<(int)pages.size();p++){
        int n=min(64,int(fs.size())-64*p);
        uint64_t bits=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
        for(int k=0;k<63&&bits;k++)if(s[k]>=-16)
            bits&=pages[p].t[k][s[k]+16];
        while(bits){
            int j=64*p+__builtin_ctzll(bits);
            if(covers(f,j))return j;
            bits&=bits-1;
        }
    }
    return -1;
}
int image(int j,int p){
    W w;for(int a:ws[j])w.push_back(pc[p][a]);
    auto it=wi.find(w);if(it!=wi.end())return it->second;
    F f;for(auto&x:fs[j]){
        V y{};for(int i=0;i<3;i++)for(int k=0;k<3;k++)y[3*i+k]=x[3*perms[p][i]+k];
        f.push_back(y);
    }
    return add(move(w),move(f));
}
void symmetrize(){
    vector<int> g;set<int> done;
    for(int j:gens){
        if(done.count(j))continue;g.push_back(j);
        for(int p=0;p<6;p++)done.insert(image(j,p));
    }
    gens=move(g);assert(done.size()==fs.size());
}
int main(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)cols.push_back({a,b,c});
    for(int i=1;i<64;i++){auto c=cols[i];for(int&x:c)x=-x;cols.push_back(c);}
    for(auto c:cols){
        array<V,3> ds{};for(int r=0;r<3;r++)for(int i=0;i<3;i++)for(int k=1;k<=3;k++)
            ds[r][3*i+k-1]=((c[i]>=k)-(c[i]<=-k))*(r==i?-2:1);
        delta.push_back(ds);
    }
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a||b||c)dirs.push_back({a?a-1:15,b?b+2:15,c?c+5:15});
    stable_sort(dirs.begin(),dirs.end(),[](C a,C b){return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);});
    C p={0,1,2};do{
        perms.push_back(p);pc.push_back({});
        for(auto c:cols){C z={c[p[0]],c[p[1]],c[p[2]]};
            pc.back().push_back(find(cols.begin(),cols.end(),z)-cols.begin());}
    }while(next_permutation(p.begin(),p.end()));
    auto end=Clock::now()+chrono::seconds(254);
    gens.push_back(add({},F{V{}}));
    for(int stage=0;stage<4;stage++){
        if(stage==3)symmetrize();
        vector<int> A;
        for(int i=0;i<127;i++){
            auto [a,b,c]=cols[i];
            if(stage==0 && !(a==b&&b==c))continue;
            if(stage==1 && !(b==c&&((a&&b)||!i)))continue;
            if(stage==2 && b!=c)continue;
            A.push_back(i);
        }
        cout<<"333 stage "<<stage<<" alphabet "<<A.size()<<" seed references "<<fs.size()<<endl;
        string stem="s"+to_string(stage);
        FILE*t=fopen((stem+".targets").c_str(),"wb");assert(t);
        long long edges=0,witnesses=0;int maxdepth=0;string status="closed";
        for(int g=0;g<(int)gens.size();g++){
            int j=gens[g];maxdepth=max(maxdepth,int(ws[j].size()));
            if(maxdepth>=58){status="depth limit";break;}
            for(int c:A){
                if(Clock::now()>end||fs.size()>450000){status="resource limit";goto done;}
                auto f=nextf(fs[j],c);W w=ws[j];w.push_back(c);
                if(f.empty()){
                    cout<<"EMPTY";for(int a:w){auto z=cols[a];cout<<" ("<<z[0]<<","<<z[1]<<","<<z[2]<<")";}
                    cout<<endl;status="empty";goto done;
                }
                int h=target(f);
                if(h<0){
                    h=add(move(w),minimize(move(f)));gens.push_back(h);
                    if(stage==3)for(int p=1;p<6;p++)image(h,p);
                }else{assert(covers(f,h));}
                for(int k=0;k<4;k++)fputc((h>>(8*k))&255,t);
                edges++;witnesses+=fs[h].size();
            }
        }
        done:
        fclose(t);
        FILE*u=fopen((stem+".words").c_str(),"wb");assert(u);
        map<int,int> hist;long long ns=0;int mx=0;
        for(int j=0;j<(int)ws.size();j++){
            auto&w=ws[j];hist[w.size()]++;ns+=fs[j].size();mx=max(mx,int(fs[j].size()));
            fputc(w.size(),u);if(!w.empty())fwrite(w.data(),1,w.size(),u);
        }
        fclose(u);
        cout<<status<<" edges "<<edges<<" witnesses "<<witnesses<<" refs "<<fs.size()
            <<" gens "<<gens.size()<<" states "<<ns<<" max_frontier "<<mx
            <<" max_source_depth "<<maxdepth<<" ref_depths";
        for(auto [d,n]:hist)cout<<" "<<d<<":"<<n;
        cout<<endl;
        if(status!="closed")break;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="staged_333_") as tmp:
    p = Path(tmp)
    (p/"s.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "s.cc", "-o", "s"], cwd=p, check=True)
    subprocess.run([str(p/"s")], cwd=p, check=True)
    for f in sorted([*p.glob("*.words"), *p.glob("*.targets")]):
        print(f.name, hashlib.sha256(f.read_bytes()).hexdigest())
```
