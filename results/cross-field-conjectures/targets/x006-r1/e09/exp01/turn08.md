```python
import hashlib, shutil, subprocess, tempfile
from pathlib import Path

# Approach the 127-column closure through nested 333 subalphabets: unlock
# one, then two, then three nonzero tags in row 3. Unlike ordinary BFS,
# retire a reference orbit once it covers another still-active orbit.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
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
    for(int k=0;k<9;k++)if(a[k]>b[k])return false;return true;
#endif
}
vector<C> cols,dirs;
array<array<V,3>,127> ds{};
array<int,127> sw{};
vector<F> fs;
vector<W> words;
vector<int> gens,owner;
vector<bool> live;
struct Page{uint64_t active=0,tab[63][26]{};};
vector<Page> pages;
size_t nstates=0;
F step(const F&f,int c){
    F out;out.reserve(f.size()*3);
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
bool covers(const F&x,int j){
    for(auto&y:fs[j]){
        bool ok=false;for(auto&a:x)if(le(a,y)){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
F minimize(F x){
    sort(x.begin(),x.end());F f;
    for(auto&y:x){
        bool dom=false;for(auto&a:f)if(le(a,y)){dom=true;break;}
        if(!dom)f.push_back(y);
    }
    return f;
}
array<int,63> sig(const F&f){
    array<int,63>s;s.fill(1000);
    for(auto&x:f)for(int j=0;j<63;j++){
        auto d=dirs[j];s[j]=min(s[j],x[d[0]]+x[d[1]]+x[d[2]]);
    }
    return s;
}
int add(W w,F f,int g){
    int j=fs.size();assert(!f.empty());
    if(j%64==0)pages.emplace_back();
    auto s=sig(f);auto bit=uint64_t(1)<<(j%64);pages.back().active|=bit;
    for(int k=0;k<63;k++)for(int h=-16;h<=s[k];h++)pages.back().tab[k][h+16]|=bit;
    nstates+=f.size();fs.push_back(move(f));words.push_back(move(w));owner.push_back(g);
    return j;
}
void orbit(W w,F f){
    int g=gens.size();gens.push_back(fs.size());live.push_back(true);
    W u=w;for(auto&c:u)c=sw[c];
    if(u==w){add(move(w),move(f),g);return;}
    F a=f;for(auto&x:a)for(int k=0;k<3;k++)swap(x[k],x[k+3]);
    add(move(w),move(f),g);add(move(u),move(a),g);
}
int target(const F&x,int exclude=-1){
    if(exclude!=0&&covers(x,0))return 0;
    auto s=sig(x);
    for(int p=0;p<(int)pages.size();p++){
        uint64_t bits=pages[p].active;
        for(int k=0;k<63&&bits;k++)if(s[k]>=-16)bits&=pages[p].tab[k][s[k]+16];
        while(bits){
            int j=64*p+__builtin_ctzll(bits);
            if(owner[j]!=exclude&&covers(x,j))return j;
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
        C c=cols[j];swap(c[0],c[1]);sw[j]=find(cols.begin(),cols.end(),c)-cols.begin();
        for(int r=0;r<3;r++)for(int i=0;i<3;i++)for(int k=1;k<=3;k++)
            ds[j][r][3*i+k-1]=((cols[j][i]>=k)-(cols[j][i]<=-k))*(r==i?-2:1);
        for(auto&d:ds[j])if(le(d,V{}))freeletter[j]=true;
    }
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a||b||c)dirs.push_back({a?a-1:15,b?b+2:15,c?c+5:15});
    stable_sort(dirs.begin(),dirs.end(),[](C a,C b){return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);});
    orbit({},F{V{}});
    auto end=Clock::now()+chrono::seconds(254);
    for(int b=1;b<=3;b++){
        vector<int>A;int nf=0;
        for(int c=0;c<127;c++)if(abs(cols[c][2])<=b){
            if(freeletter[c])nf++;else A.push_back(c);
        }
        cout<<"33"<<b<<" alphabet "<<nf+A.size()<<" self loops "<<nf<<" initial refs "<<fs.size()<<endl;
        FILE*t=fopen(("s"+to_string(b)+".cert").c_str(),"wb");assert(t);
        long long edges=0,witnesses=0;int depth=0,retired=0;string status="closed";
        for(int g=0;g<(int)gens.size();g++){
            if(!live[g])continue;
            int j=gens[g];
            if(g){
                int h=target(fs[j],g);
                if(h>=0){
                    assert(live[owner[h]]&&covers(fs[j],h));
                    for(int i=j;i<(int)fs.size()&&owner[i]==g;i++)
                        pages[i/64].active &= ~(uint64_t(1)<<(i%64));
                    live[g]=false;retired++;
                    put32(t,g);put32(t,-1);put32(t,h);continue;
                }
            }
            depth=max(depth,int(words[j].size()));
            if(depth>=60){status="depth limit";break;}
            for(int c:A){
                if(Clock::now()>end||nstates>27000000||fs.size()>700000){
                    status="resource limit";goto done;
                }
                F x=step(fs[j],c);W w=words[j];w.push_back(c);
                if(x.empty()){
                    cout<<"EMPTY in arrival order:";
                    for(int id:w){auto v=cols[id];cout<<" ("<<v[0]<<","<<v[1]<<","<<v[2]<<")";}
                    cout<<endl;status="empty";goto done;
                }
                int h=target(x);
                if(h<0){h=fs.size();orbit(move(w),minimize(x));}
                assert(covers(x,h));
                witnesses+=fs[h].size();edges++;
                put32(t,g);put32(t,c);put32(t,h);
            }
        }
        done:
        fclose(t);
        map<int,int> hist;int mx=0,active=0;
        FILE*f=fopen(("s"+to_string(b)+".words").c_str(),"wb");assert(f);
        for(int j=0;j<(int)fs.size();j++){
            auto&w=words[j];fputc(w.size(),f);if(!w.empty())fwrite(w.data(),1,w.size(),f);
            if(live[owner[j]]){hist[w.size()]++;mx=max(mx,int(fs[j].size()));active++;}
        }
        fclose(f);
        cout<<status<<" generator edges "<<edges<<" witnesses "<<witnesses<<" retired this stage "<<retired
            <<" total gens "<<gens.size()<<" total refs "<<fs.size()<<" active refs "<<active
            <<" total stored states "<<nstates<<" max active frontier "<<mx<<" max source depth "<<depth
            <<" active ref depths";for(auto [d,n]:hist)cout<<" "<<d<<":"<<n;
        cout<<endl;
        if(status!="closed")break;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="tier_faces_") as tmp:
    p = Path(tmp)
    (p / "f.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "f.cc", "-o", "f"], cwd=p, check=True)
    subprocess.run([str(p / "f")], cwd=p, check=True)
    for f in sorted([*p.glob("*.words"), *p.glob("*.cert")]):
        print(f.name, hashlib.sha256(f.read_bytes()).hexdigest())
```
