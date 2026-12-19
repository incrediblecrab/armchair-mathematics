```python
from pathlib import Path
import tempfile, subprocess

# A parity-pure row of seven, translated to height and parity zero,
# attains all even sums at lengths 2..5. Pair the 30 outsiders in
# their four (y mod 2,x mod 2) cells. Do not assume a dominant label:
# compute which external pair multisets work for EVERY local pairing.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using W=unsigned long long;
using I=long long;
constexpr int cap=7;
W u(int t){return 1ULL<<(4*t);}
int g(W w,int t){return (w>>(4*t))&15;}
int len(W w){int s=0;for(;w;w>>=4)s+=w&15;return s;}
bool sub(W p,W q){
    for(int t=0;t<9;++t)if(g(p,t)>g(q,t))return false;
    return true;
}
int lab(int a,int b){return 5*(a+b)%9;}
using Vec=vector<W>;
using Map=unordered_map<W,Vec>;
Map tab[31];
Vec bad;
void makebad(int t,int rem,W w,array<unsigned,9>d){
    if(!rem){bad.push_back(w);return;}
    if(t==9)return;
    for(int a=0;a<=rem;++a){
        makebad(t+1,rem-a,w+a*u(t),d);
        for(int k=8;k;--k)d[k]|=((d[k-1]<<t)&511u)|(d[k-1]>>(9-t));
        if((d[7]|d[8])&1)break;
    }
}
bool has(int s,W w,W v){
    auto it=tab[s].find(w);
    return it!=tab[s].end() && binary_search(it->second.begin(),it->second.end(),v);
}
int last(W w){return w?(63-__builtin_clzll(w))/4:0;}
void cells(int b){
    for(auto &t:tab)t.clear();
    sort(bad.begin(),bad.end());tab[0][0]=bad;
    // Even cell: fix the newly added last vertex, and try every
    // partner. Odd cell: every possible unmatched vertex must work
    // with the SAME external multiset. Generate even cells from
    // size s-2, not s-1 (the latter need not have a common extension).
    for(int s=1;s<=min(2*b+1,30);++s){
        auto &out=tab[s];
        if(s%2){
            for(const auto &[w,E]:tab[s-1])for(int j=last(w);j<9;++j){
                if(g(w,j)>=cap)continue;
                W h=w+u(j);Vec ok;
                for(W e:E){
                    bool good=true;
                    for(int t=0;t<j && good;++t)if(g(w,t))good=has(s-1,h-u(t),e);
                    if(good)ok.push_back(e);
                }
                if(!ok.empty())out.emplace(h,move(ok));
            }
        }else{
            for(const auto &[w,E]:tab[s-2])for(int j=last(w);j<9;++j){
                if(g(w,j)>=cap)continue;
                W a=w+u(j);
                for(int l=j;l<9;++l){
                    if(g(a,l)>=cap)continue;
                    W v=u(lab(j,l)),h=a+u(l);Vec ok;
                    for(W e:E)if(g(e,lab(j,l))){
                        W ext=e-v;bool good=true;
                        for(int t=0;t<j && good;++t)if(g(w,t))
                            good=has(s-2,a-u(t),ext+u(lab(t,l)));
                        if(good)ok.push_back(ext);
                    }
                    if(!ok.empty())out.emplace(h,move(ok));
                }
            }
        }
    }
}
W canonical(W h){
    int prev=-1;W w=0;
    for(int t=0;t<9;++t)for(int i=0;i<g(h,t);++i){
        if(prev<0)prev=t;else{w+=u(lab(prev,t));prev=-1;}
    }
    return w;
}
struct Bucket{int s;W p;Vec cells;};
using Index=map<pair<int,W>,Vec>;
map<W,Index> byB;
using Side=map<pair<int,W>,vector<pair<const Vec*,const Vec*>>>;
void choices(const Index &idx,W B,Side& side){
    for(const auto &[i,v]:idx)for(const auto &[j,w]:idx){
        auto [s,p]=i;auto [t,q]=j;
        if(s+t>30 || !sub(q,B-p))continue;
        side[{s+t,p+q}].emplace_back(&v,&w);
    }
}
bool capped(W a,W b){
    for(int t=0;t<9;++t)if(g(a,t)+g(b,t)>cap)return false;
    return true;
}
struct Table{
    unsigned v[17][2]{};
    int n=0;
    Table(){v[0][0]=1;}
    bool push(W w,int yp,int xp){
        constexpr unsigned mask=(1u<<18)-1;
        for(int t=0;t<9;++t){
            int y=t+9*((t%2)!=yp);
            for(int j=0;j<g(w,t);++j){
                for(int k=min(++n,16);k>0;--k)for(int r=0;r<2;++r){
                    unsigned z=v[k-1][r^xp];
                    v[k][r]|=((z<<y)&mask)|(z>>(18-y));
                }
                for(int k=13;k<=16;++k)if(v[k][0]&1)return false;
            }
        }
        return true;
    }
};
void run(int b){
    bad.clear();array<unsigned,9>d{};d[0]=1;makebad(0,b,0,d);
    cells(b);byB.clear();
    I ncell=0,relations=0;
    for(int s=0;s<=30;++s)for(const auto &[w,E]:tab[s]){
        ++ncell;W p=canonical(w);
        for(W e:E){++relations;byB[p+e][{s,p}].push_back(w);}
    }
    printf("b=%d exceptional=%zu admissible single cells=%lld external relations=%lld\n",
           b,bad.size(),ncell,relations);fflush(stdout);
    I raw=0,raw0=0,work=0,completed=0,alive=0,oversized=0;
    for(auto &[B,idx]:byB){
        assert(binary_search(bad.begin(),bad.end(),B));
        Index even;
        for(auto &[key,v]:idx){
            Vec vv;for(W w:v)if(!g(w,0))vv.push_back(w);
            if(!vv.empty())even[key]=move(vv);
        }
        Side E,O;choices(even,B,E);choices(idx,B,O);
        I total=0;
        for(auto &[key,V]:E){
            auto [s,p]=key;auto it=O.find({30-s,B-p});if(it==O.end())continue;
            I e=0,o=0;
            for(auto [v,w]:V)e+=(I)v->size()*w->size();
            for(auto [v,w]:it->second)o+=(I)v->size()*w->size();
            total+=e*o;
        }
        raw+=total;if(!total)continue;
        ++raw0;
        // Report large joins rather than quietly truncating their search.
        if(total>50000000 || work+total>120000000){++oversized;continue;}
        work+=total;++completed;
        for(auto &[key,V]:E){
            auto [s,p]=key;auto it=O.find({30-s,B-p});if(it==O.end())continue;
            for(auto [v,w]:V)for(W a:*v){
                Table t;if(!t.push(a,0,0))continue;
                for(W c:*w)if(capped(a,c)){
                    Table t2=t;if(!t2.push(c,0,1))continue;
                    for(auto [xx,zz]:it->second)for(W x:*xx){
                        Table t3=t2;if(!t3.push(x,1,0))continue;
                        for(W z:*zz)if(capped(x,z)){
                            Table t4=t3;if(t4.push(z,1,1)){
                                if(++alive<=4)printf("  unresolved parity profile: %llx %llx %llx %llx\n",a,c,x,z);
                            }
                        }
                    }
                }
            }
        }
    }
    printf("b=%d canonical totals with completions=%lld raw tuples=%lld completed totals=%lld "
           "raw tuples in completed totals=%lld unresolved there=%lld unprocessed large totals=%lld\n",
           b,raw0,raw,completed,work,alive,oversized);fflush(stdout);
}
int main(){for(int b:{13,14,15})run(b);}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"local_pairs"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
