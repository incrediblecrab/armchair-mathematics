```python
import hashlib, shutil, subprocess, tempfile
from pathlib import Path

# Grow the 333 alphabet by whole agent-permutation orbits. Keep the deeper
# references when enlarging the alphabet. A chore with a zero entry or a
# good with only one nonzero entry has a recipient with delta<=0 everywhere;
# these 45 nonzero letters can be certified by self-loops at every stage.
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
using C=array<int,3>; using V=array<int8_t,16>; using F=vector<V>;
using W=vector<uint8_t>; using Clock=chrono::steady_clock;
bool le(const V&a,const V&b){
#ifdef __SSE2__
    return !_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_loadu_si128((const __m128i*)a.data()),
                                              _mm_loadu_si128((const __m128i*)b.data())));
#else
    for(int h=0;h<9;h++)if(a[h]>b[h])return false; return true;
#endif
}
vector<C> cols,perms,dirs;
vector<vector<int>> pc;
array<array<V,3>,127> ds{};
vector<F> refs;
vector<W> words;
vector<int> gens;
struct Page{uint64_t t[63][26]{};};
vector<Page> pages;
size_t nstates=0;
F step(const F&f,int c){
    F out;out.reserve(3*f.size());
    for(auto&x:f)for(auto&d:ds[c]){
#ifdef __SSE2__
        auto a=_mm_add_epi8(_mm_loadu_si128((const __m128i*)x.data()),
                            _mm_loadu_si128((const __m128i*)d.data()));
        if(_mm_movemask_epi8(_mm_cmpgt_epi8(a,_mm_set1_epi8(3))))continue;
        V y;_mm_storeu_si128((__m128i*)y.data(),a);out.push_back(y);
#else
        V y{};bool ok=true;for(int k=0;k<9;k++){y[k]=x[k]+d[k];ok&=y[k]<=3;}
        if(ok)out.push_back(y);
#endif
    }
    return out;
}
bool covers(const F&f,int j){
    for(auto&y:refs[j]){
        bool ok=false;for(auto&x:f)if(le(x,y)){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
F minimize(F f){
    sort(f.begin(),f.end());F out;
    for(auto&y:f){
        bool dom=false;for(auto&x:out)if(le(x,y)){dom=true;break;}
        if(!dom)out.push_back(y);
    }
    return out;
}
array<int,63> sig(const F&f){
    array<int,63>s;s.fill(1000);
    for(auto&x:f)for(int j=0;j<63;j++){
        auto d=dirs[j];s[j]=min(s[j],x[d[0]]+x[d[1]]+x[d[2]]);
    }
    return s;
}
int add(W w,F f){
    int j=refs.size();assert(!f.empty());
    if(j%64==0)pages.emplace_back();
    auto s=sig(f);
    for(int k=0;k<63;k++)for(int h=-16;h<=s[k];h++)
        pages.back().t[k][h+16]|=uint64_t(1)<<(j%64);
    nstates+=f.size();refs.push_back(move(f));words.push_back(move(w));return j;
}
void orbit(const W&w,const F&f){
    gens.push_back(refs.size());set<W> seen;
    for(int j=0;j<6;j++){
        W u;for(int c:w)u.push_back(pc[j][c]);
        if(!seen.insert(u).second)continue;
        F a;a.reserve(f.size());
        for(auto&x:f){
            V y{};for(int i=0;i<3;i++)for(int k=0;k<3;k++)y[3*i+k]=x[3*perms[j][i]+k];
            a.push_back(y);
        }
        add(move(u),move(a));
    }
}
int target(const F&f){
    if(covers(f,0))return 0;
    auto s=sig(f);
    for(int p=0;p<(int)pages.size();p++){
        int n=min(64,int(refs.size())-64*p);
        uint64_t bits=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
        for(int k=0;k<63&&bits;k++)if(s[k]>=-16)bits&=pages[p].t[k][s[k]+16];
        while(bits){
            int j=64*p+__builtin_ctzll(bits);
            if(covers(f,j))return j;
            bits&=bits-1;
        }
    }
    return -1;
}
void put32(FILE*f,int x){uint32_t u=x;for(int k=0;k<4;k++)fputc((u>>(8*k))&255,f);}
int main(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)cols.push_back({a,b,c});
    for(int j=1;j<64;j++){auto c=cols[j];for(auto&v:c)v=-v;cols.push_back(c);}
    array<bool,127> freeletter{};
    for(int j=0;j<127;j++){
        for(int r=0;r<3;r++)for(int i=0;i<3;i++)for(int k=1;k<=3;k++)
            ds[j][r][3*i+k-1]=((cols[j][i]>=k)-(cols[j][i]<=-k))*(r==i?-2:1);
        for(auto&d:ds[j])if(le(d,V{}))freeletter[j]=true;
    }
    assert(count(freeletter.begin(),freeletter.end(),true)==46);
    C p={0,1,2};do{
        perms.push_back(p);pc.push_back({});
        for(auto c:cols){C y={c[p[0]],c[p[1]],c[p[2]]};
            pc.back().push_back(find(cols.begin(),cols.end(),y)-cols.begin());}
    }while(next_permutation(p.begin(),p.end()));
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a||b||c)dirs.push_back({a?a-1:15,b?b+2:15,c?c+5:15});
    stable_sort(dirs.begin(),dirs.end(),[](C a,C b){return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);});
    orbit({},F{V{}});
    auto end=Clock::now()+chrono::seconds(250);
    for(int stage=0;stage<5;stage++){
        vector<int>A;
        for(int j=0;j<127;j++){
            if(freeletter[j])continue;
            C x=cols[j];for(auto&v:x)v=abs(v);sort(x.begin(),x.end());
            if(x[0]==x[2]||(stage>=1&&x==C{2,2,3})||(stage>=2&&x==C{1,1,2})||
               (stage>=3&&x==C{1,2,3})||stage==4)A.push_back(j);
        }
        cout<<"333 stage "<<stage<<" alphabet incl. self-loops "<<46+A.size()
            <<" seed refs "<<refs.size()<<endl;
        FILE*t=fopen(("s"+to_string(stage)+".targets").c_str(),"wb");assert(t);
        long long edges=0,witnesses=0;int depth=0;string status="closed";
        for(int g=0;g<(int)gens.size();g++){
            int j=gens[g];depth=max(depth,int(words[j].size()));
            if(depth>=58){status="depth limit";break;}
            for(int c:A){
                if(Clock::now()>end||nstates>14000000||refs.size()>450000){
                    status="resource limit";goto done;
                }
                F f=step(refs[j],c);W w=words[j];w.push_back(c);
                if(f.empty()){
                    cout<<"EMPTY in arrival order:";
                    for(int id:w){auto v=cols[id];cout<<" ("<<v[0]<<","<<v[1]<<","<<v[2]<<")";}
                    cout<<endl;status="empty";goto done;
                }
                int h=target(f);
                if(h<0){h=refs.size();orbit(w,minimize(f));}
                assert(covers(f,h));
                witnesses+=refs[h].size();edges++;put32(t,h);
            }
        }
        done:
        fclose(t);
        FILE*u=fopen(("s"+to_string(stage)+".words").c_str(),"wb");assert(u);
        map<int,int> hist;int mx=0;
        for(int j=0;j<(int)refs.size();j++){
            auto&w=words[j];hist[w.size()]++;mx=max(mx,int(refs[j].size()));
            fputc(w.size(),u);if(!w.empty())fwrite(w.data(),1,w.size(),u);
        }
        fclose(u);
        cout<<status<<" nontrivial generator edges "<<edges<<" witnesses "<<witnesses
            <<" gens "<<gens.size()<<" refs "<<refs.size()<<" states "<<nstates
            <<" max frontier "<<mx<<" max source depth "<<depth<<" ref depths";
        for(auto [d,n]:hist)cout<<" "<<d<<":"<<n;
        cout<<endl;
        if(status!="closed")break;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="tier_orbits_") as tmp:
    p = Path(tmp)
    (p / "a.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "a.cc", "-o", "a"], cwd=p, check=True)
    subprocess.run([str(p / "a")], cwd=p, check=True)
    for f in sorted([*p.glob("*.words"), *p.glob("*.targets")]):
        print(f.name, hashlib.sha256(f.read_bytes()).hexdigest())
```
