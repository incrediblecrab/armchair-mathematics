```python
import shutil, subprocess, tempfile
from pathlib import Path

# Prioritize uncovered 333 transitions by an exact two-item continuation test.
# For two final (+3,+3,+3) columns, put m_i=max_k D_ik. An owner sequence
# exists iff the sorted m's satisfy m[0]<=1 and m[1]<=2 (m[2]<=3 already).
# The two recipients can then be the largest and second-largest respectively.
# If both items go to the same recipient, the two nonrecipients need m<=1,
# so allowing a repeated recipient does not weaken the necessity.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <tuple>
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
vector<C> cols,dirs,perms;
vector<vector<int>> pc;
array<array<V,3>,127> ds{};
vector<F> fs;vector<W> words;
vector<int> gens,hard;
vector<bool> used;
struct Page{uint64_t t[63][26]{};};
vector<Page> pages;
size_t stored=0;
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
int add(W w,F f){
    int j=fs.size();assert(!f.empty());
    if(j%64==0)pages.emplace_back();
    auto s=sig(f);auto bit=uint64_t(1)<<(j%64);
    for(int k=0;k<63;k++)for(int h=-16;h<=s[k];h++)pages.back().t[k][h+16]|=bit;
    stored+=f.size();fs.push_back(move(f));words.push_back(move(w));return j;
}
int target(const F&x){
    if(covers(x,0))return 0;
    auto s=sig(x);
    for(int p=0;p<(int)pages.size();p++){
        int n=min(64,int(fs.size())-64*p);
        uint64_t bits=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
        for(int k=0;k<63&&bits;k++)if(s[k]>=-16)bits&=pages[p].t[k][s[k]+16];
        while(bits){
            int j=64*p+__builtin_ctzll(bits);
            if(covers(x,j))return j;
            bits&=bits-1;
        }
    }
    return -1;
}
struct Metric{int best=-200,pass=0,top=0;};
Metric measure(const F&f){
    Metric v;
    for(auto&x:f){
        C m{};for(int i=0;i<3;i++)m[i]=*max_element(x.begin()+3*i,x.begin()+3*i+3);
        sort(m.begin(),m.end());
        int slack=min(1-m[0],2-m[1]);
        v.pass+=slack>=0;
        if(slack>v.best){v.best=slack;v.top=0;}
        v.top+=v.best==slack;
    }
    return v;
}
using Key=tuple<int,int,int,unsigned,int>;
array<priority_queue<Key,vector<Key>,greater<Key>>,3> todo;
uint32_t rng=419347;
uint32_t rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
void orbit(const W&w,const F&f){
    int g=gens.size();gens.push_back(fs.size());used.push_back(false);
    auto m=measure(f);
    assert(m.pass);
    int frac=1024*m.pass/int(f.size()),frac2=1024*m.top/int(f.size());
    int depth=w.size();auto tie=rnd();
    todo[0].emplace(m.best,frac,frac2,tie,g);
    todo[1].emplace(frac,m.best,-depth,tie,g);
    todo[2].emplace(m.best,frac2/64,-depth,tie,g);
    set<W> seen;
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
void printword(const W&w){
    for(int id:w){auto v=cols[id];cout<<" ("<<v[0]<<","<<v[1]<<","<<v[2]<<")";}
    cout<<endl;
}
void replay(const W&w){
    using State=pair<V,V>;vector<State> f(1);cout<<"independent labeled (D,R) widths: 1";
    for(int c:w){
        set<State> next;
        for(auto&x:f)for(int j=0;j<3;j++){
            State y=x;bool ok=true;
            for(int i=0;i<3;i++)for(int k=1;k<=3;k++){
                int h=3*i+k-1,v=(cols[c][i]>=k)-(cols[c][i]<=-k);
                y.first[h]+=v*(1-3*(i==j));
                y.second[h]=max<int>(y.second[h],i==j?-v:v);
                ok&=y.first[h]<=3*y.second[h];
            }
            if(ok)next.insert(y);
        }
        f.assign(next.begin(),next.end());cout<<" "<<f.size()<<flush;
    }
    cout<<endl;assert(f.empty());
}
int main(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)cols.push_back({a,b,c});
    for(int j=1;j<64;j++){auto c=cols[j];for(auto&v:c)v=-v;cols.push_back(c);}
    for(int j=0;j<127;j++){
        for(int r=0;r<3;r++)for(int i=0;i<3;i++)for(int k=1;k<=3;k++)
            ds[j][r][3*i+k-1]=((cols[j][i]>=k)-(cols[j][i]<=-k))*(r==i?-2:1);
        bool free=false;for(auto&d:ds[j])free|=le(d,V{});
        if(!free)hard.push_back(j);
    }
    assert(hard.size()==81 && (cols[63]==C{3,3,3}));
    C p={0,1,2};do{
        perms.push_back(p);pc.push_back({});
        for(auto c:cols){C y={c[p[0]],c[p[1]],c[p[2]]};
            pc.back().push_back(find(cols.begin(),cols.end(),y)-cols.begin());}
    }while(next_permutation(p.begin(),p.end()));
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a||b||c)dirs.push_back({a?a-1:15,b?b+2:15,c?c+5:15});
    stable_sort(dirs.begin(),dirs.end(),[](C a,C b){return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);});
    orbit({},F{V{}});
    auto end=Clock::now()+chrono::seconds(252);
    int fifo=0,expanded=0,depth=0,capped=0;long long edges=0,tails=0;
    int leastnum=1,leastden=1;W tight;map<int,int> ehist;
    for(;;){
        if(Clock::now()>end||stored>17000000||fs.size()>450000)break;
        int g;
        if(expanded%10==0){
            while(fifo<(int)gens.size()&&used[fifo])fifo++;
            if(fifo==(int)gens.size())break;
            g=fifo++;
        }else{
            auto&q=todo[expanded%3];
            while(!q.empty()&&used[get<4>(q.top())])q.pop();
            if(q.empty())break;g=get<4>(q.top());q.pop();
        }
        used[g]=true;int j=gens[g];int d=words[j].size();
        if(d>=54){capped++;continue;}
        expanded++;depth=max(depth,d);ehist[d]++;
        for(int c:hard){
            F x=step(fs[j],c);W w=words[j];w.push_back(c);edges++;
            if(x.empty()){
                cout<<"EMPTY in arrival order:";printword(w);replay(w);return 0;
            }
            auto v=measure(x);tails++;
            if(!v.pass){
                assert(step(step(x,63),63).empty());
                w.push_back(63);w.push_back(63);
                cout<<"EMPTY in arrival order:";printword(w);replay(w);return 0;
            }
            if(target(x)>=0)continue;
            F f=minimize(move(x));v=measure(f);
            if(int64_t(v.pass)*leastden<int64_t(leastnum)*int(f.size())){
                leastnum=v.pass;leastden=f.size();tight=w;
            }
            orbit(w,f);
        }
    }
    cout<<"expanded "<<expanded<<" generator edges "<<edges<<" certified two-good tails "<<tails
        <<" deepest expanded "<<depth<<" depth-capped "<<capped<<" refs "<<fs.size()
        <<" generators "<<gens.size()<<" states "<<stored<<" expanded depth histogram";
    for(auto [d,n]:ehist)cout<<" "<<d<<":"<<n;
    cout<<"\nsmallest qualifying fraction in a newly added Pareto frontier: "
        <<leastnum<<"/"<<leastden<<"; projected-feasible prefix:";printword(tight);
}
'''
with tempfile.TemporaryDirectory(prefix="priority333_") as tmp:
    p = Path(tmp)
    (p / "a.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "a.cc", "-o", "a"], cwd=p, check=True)
    subprocess.run([str(p / "a")], cwd=p, check=True)
```
