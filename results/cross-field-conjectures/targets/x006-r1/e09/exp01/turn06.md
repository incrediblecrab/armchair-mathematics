```python
import hashlib, shutil, subprocess, tempfile
from pathlib import Path

# Reverse the same projected safety test. For a fixed allocation of a suffix,
# b[h] is its maximum cumulative projected deficit over prefixes, including
# the empty prefix. Prepending a recipient gives b' = max(0, delta + b).
# No state with b[h]>3 is dropped: an earlier item might offset that deficit.
# A word has an empty forward projected frontier iff no reverse state is <=3.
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
using Sig=array<int,64>;
const V z{};
bool le(const V&a,const V&b){
#ifdef __SSE2__
    return !_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_loadu_si128((const __m128i*)a.data()),
                                             _mm_loadu_si128((const __m128i*)b.data())));
#else
    for(int k=0;k<9;k++)if(a[k]>b[k])return false;
    return true;
#endif
}
V prepend(const V&b,const V&d){
#ifdef __SSE2__
    auto t=_mm_add_epi8(_mm_loadu_si128((const __m128i*)b.data()),
                        _mm_loadu_si128((const __m128i*)d.data()));
    V v;
    _mm_storeu_si128((__m128i*)v.data(),_mm_andnot_si128(_mm_cmpgt_epi8(_mm_setzero_si128(),t),t));
    return v;
#else
    V v{};for(int k=0;k<9;k++)v[k]=max(0,int(b[k])+d[k]);return v;
#endif
}
bool covers(const F&x,const F&y){
    for(auto&b:y){
        bool ok=false;for(auto&a:x)if(le(a,b)){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
F minimize(F x){
    sort(x.begin(),x.end());F f;
    for(auto&b:x){
        bool dom=false;for(auto&a:f)if(le(a,b)){dom=true;break;}
        if(!dom)f.push_back(b);
    }
    return f;
}
vector<C> cols,dirs,perms;
vector<vector<int>> pc;
array<array<V,3>,127> delta{};
vector<W> words;
vector<F> fs;
vector<int> gens,owner;
vector<bool> skipped;
struct Page{uint64_t t[64][16]{};};
vector<Page> pages;
size_t totalstates=0;
Sig signature(const F&f){
    Sig s;s.fill(10000);
    for(auto&b:f){
        int sum=0;for(int h=0;h<9;h++)sum+=b[h];s[0]=min(s[0],sum);
        for(int j=0;j<63;j++){
            auto d=dirs[j];s[j+1]=min(s[j+1],b[d[0]]+b[d[1]]+b[d[2]]);
        }
    }
    return s;
}
int add(W w,F f,int g){
    int j=fs.size();assert(!f.empty());
    if(j%64==0)pages.emplace_back();
    auto s=signature(f);
    for(int k=0;k<64;k++)for(int h=0;h<=min(s[k],15);h++)
        pages.back().t[k][h]|=uint64_t(1)<<(j%64);
    totalstates+=f.size();
    words.push_back(move(w));fs.push_back(move(f));owner.push_back(g);
    return j;
}
int target(const F&f,int exclude=-1){
    if(exclude!=0&&covers(f,fs[0]))return 0;
    auto s=signature(f);
    for(int p=0;p<(int)pages.size();p++){
        int n=min(64,int(fs.size())-64*p);
        uint64_t bits=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
        for(int k=0;k<64&&bits;k++)bits&=pages[p].t[k][min(s[k],15)];
        while(bits){
            int j=64*p+__builtin_ctzll(bits);
            if(owner[j]!=exclude && !skipped[owner[j]] && covers(f,fs[j]))return j;
            bits&=bits-1;
        }
    }
    return -1;
}
void orbit(const W&w,const F&f){
    int g=gens.size();gens.push_back(fs.size());skipped.push_back(false);
    set<F> seen;
    for(int j=0;j<6;j++){
        W u;for(int c:w)u.push_back(pc[j][c]);
        F a;
        for(auto&b:f){
            V t{};for(int i=0;i<3;i++)for(int k=0;k<3;k++)t[3*i+k]=b[3*perms[j][i]+k];
            a.push_back(t);
        }
        sort(a.begin(),a.end());
        if(seen.insert(a).second)add(move(u),move(a),g);
    }
}
void put32(FILE*f,int x){uint32_t u=x;for(int i=0;i<4;i++)fputc((u>>(8*i))&255,f);}
int main(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)cols.push_back({a,b,c});
    for(int j=1;j<64;j++){auto c=cols[j];for(auto&v:c)v=-v;cols.push_back(c);}
    for(int j=0;j<127;j++)for(int r=0;r<3;r++)for(int i=0;i<3;i++)for(int k=1;k<=3;k++)
        delta[j][r][3*i+k-1]=((cols[j][i]>=k)-(cols[j][i]<=-k))*(r==i?-2:1);
    C p={0,1,2};do{
        perms.push_back(p);pc.push_back({});
        for(auto c:cols){C y={c[p[0]],c[p[1]],c[p[2]]};
            pc.back().push_back(find(cols.begin(),cols.end(),y)-cols.begin());}
    }while(next_permutation(p.begin(),p.end()));
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a||b||c)dirs.push_back({a?a-1:15,b?b+2:15,c?c+5:15});
    stable_sort(dirs.begin(),dirs.end(),[](C a,C b){return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);});
    orbit({},F{z});
    V three;three.fill(3);
    auto end=Clock::now()+chrono::seconds(250);
    for(int stage=0;stage<3;stage++){
        vector<int>A;
        for(int c=0;c<127;c++){
            auto [a,b,d]=cols[c];
            if(stage==0 && !(a==b&&b==d))continue;
            if(stage==1 && !(a==b||b==d||d==a))continue;
            A.push_back(c);
        }
        stable_sort(A.begin(),A.end(),[](int a,int b){
            auto weight=[](C t){return abs(t[0])+abs(t[1])+abs(t[2]);};
            return weight(cols[a])>weight(cols[b]);
        });
        cout<<"reverse 333, stage "<<stage<<", alphabet "<<A.size()<<", seeds "<<fs.size()<<endl;
        FILE*t=fopen(("s"+to_string(stage)+".targets").c_str(),"wb");assert(t);
        long long edges=0,witnesses=0;int depth=0,pruned=0;string status="closed";
        for(int g=0;g<(int)gens.size();g++){
            if(skipped[g])continue;
            int j=gens[g];
            int h=target(fs[j],g);
            if(h>=0){
                assert(covers(fs[j],fs[h])&&!covers(fs[h],fs[j]));
                skipped[g]=true;pruned++;put32(t,g);put32(t,-1);put32(t,h);continue;
            }
            depth=max(depth,int(words[j].size()));
            if(depth>=60){status="depth limit";break;}
            for(int c:A){
                if(Clock::now()>end||totalstates>16000000||fs.size()>500000){
                    status="resource limit";goto done;
                }
                F x;
                for(auto&b:fs[j])for(auto&d:delta[c])x.push_back(prepend(b,d));
                W w=words[j];w.push_back(c); // stored last item first
                if(!any_of(x.begin(),x.end(),[&](const V&v){return le(v,three);})){
                    cout<<"BAD in forward arrival order:";
                    for(auto it=w.rbegin();it!=w.rend();it++){
                        auto v=cols[*it];cout<<" ("<<v[0]<<","<<v[1]<<","<<v[2]<<")";
                    }
                    cout<<endl;status="no feasible reverse demand";goto done;
                }
                int dest=target(x);
                if(dest<0){dest=fs.size();orbit(w,minimize(x));}
                assert(covers(x,fs[dest]));
                put32(t,g);put32(t,c);put32(t,dest);
                witnesses+=fs[dest].size();edges++;
            }
        }
        done:
        fclose(t);
        map<int,int> hist;int mx=0,active=0;
        for(int j=0;j<(int)fs.size();j++)if(!skipped[owner[j]]){
            hist[words[j].size()]++;mx=max(mx,int(fs[j].size()));active++;
        }
        cout<<status<<" edges "<<edges<<" witnesses "<<witnesses<<" gens "<<gens.size()
            <<" refs "<<fs.size()<<" active_refs "<<active<<" newly_skipped_orbits "<<pruned
            <<" total_states "<<totalstates<<" max_active_frontier "<<mx<<" max_source_depth "<<depth
            <<" active_ref_depths";
        for(auto [d,n]:hist)cout<<" "<<d<<":"<<n;
        cout<<endl;
        if(status!="closed")break;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="reverse333_") as tmp:
    p = Path(tmp)
    (p / "r.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "r.cc", "-o", "r"], cwd=p, check=True)
    subprocess.run([str(p / "r")], cwd=p, check=True)
    for f in sorted(p.glob("*.targets")):
        print(f.name, "SHA256", hashlib.sha256(f.read_bytes()).hexdigest())
```
