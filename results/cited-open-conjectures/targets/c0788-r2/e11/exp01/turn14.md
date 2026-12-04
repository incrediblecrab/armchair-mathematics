```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;
using W=unsigned long long;
constexpr W one=1;
constexpr unsigned mask=(1u<<18)-1;
W unit(int i){return one<<(4*i);}
int get(W x,int i){return (x>>(4*i))&15;}
unsigned rot(unsigned m,int y){return ((m<<y)&mask)|(m>>(18-y));}
vector<W> exceptions(int b,int forbid){
    vector<W> bad;
    auto rec=[&](auto&&self,int t,int rem,W w,array<unsigned,9>d)->void{
        if(!rem){bad.push_back(w);return;}
        if(t==9)return;
        for(int n=0;n<=rem;++n){
            self(self,t+1,rem-n,w+n*unit(t),d);
            bool fail=false;
            for(int k=8;k;--k){
                d[k]|=((d[k-1]<<t)&511u)|(d[k-1]>>(9-t));
                fail|=(forbid>>k)&d[k]&1;
            }
            if(fail)return;
        }
    };
    array<unsigned,9>d{};d[0]=1;rec(rec,0,b,0,d);return bad;
}
set<W> defs;
map<W,int> ix;
int add[64][64],inc[64][9];
map<pair<W,W>,W> cache;
W join(W a,W b){
    if(a>b)swap(a,b);
    auto key=make_pair(a,b);
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    W r=0;
    for(W i=a;i;i&=i-1)for(W j=b;j;j&=j-1){
        int k=add[__builtin_ctzll(i)][__builtin_ctzll(j)];
        if(k<0)return cache[key]=0;
        r|=one<<k;
    }
    return cache[key]=r;
}
struct Cell{W sig;int s;vector<W> data;};
struct Pair{W sig;int s;vector<pair<int,int>> choices;I count=0;};
vector<Cell> C[2];vector<Pair>P[2];
bool capped(W a,W b,int bound){
    for(int t=0;t<9;++t)if(get(a,t)+get(b,t)>bound)return false;
    return true;
}
bool forces(array<W,4> cells){
    // Marked row translated to horizontal parity 0, height 0.
    // Its k=2,3,4,5,6 sums fill the even coset. Thus any
    // 12..16 outsiders with even x and zero height suffice.
    unsigned d[17][2]{};d[0][0]=1;int n=0;
    for(int i=0;i<4;++i)for(int t=0;t<9;++t){
        int y=t+9*((t%2)!=(i/2)),r=i%2;
        for(int a=0;a<get(cells[i],t);++a){
            for(int k=min(++n,16);k;--k)for(int e=0;e<2;++e)
                d[k][e]|=rot(d[k-1][e^r],y);
            for(int k=12;k<=16;++k)if(d[k][0]&1)return true;
        }
    }
    return false;
}
void solve8(){
    for(int b:{13,14}){
        auto bad=exceptions(b,(1<<6)|(1<<7)|(1<<8));
        for(W w:bad){
            int t=0;for(int a=0;a<9;++a)if(get(w,a)>get(w,t))t=a;
            assert(t%3 && get(w,t)>=b-5 && 2*(b-5)-2>b);
            if(t!=1)continue;
            auto sub=[&](auto&&self,int j,W z)->void{
                if(j==9){defs.insert(z);return;}
                for(int n=0;n<=(j==1?0:get(w,j));++n)self(self,j+1,z+n*unit(j));
            };
            sub(sub,0,0);
        }
    }
    // A one/two-pair exchange cannot change the dominant label:
    // at least b-7 old dominant pairs remain, and a new dominant
    // would contribute at least b-5 more. Normalize the unit to 1.
    assert(defs.size()<64);
    for(W w:defs){int n=ix.size();ix[w]=n;}
    auto idx=[](W w){auto it=ix.find(w);return it==ix.end()?-1:it->second;};
    for(auto [u,i]:ix){
        for(int t=0;t<9;++t)inc[i][t]=idx(u+unit(t));
        for(auto [v,j]:ix)add[i][j]=idx(u+v);
    }
    printf("pure 8: common-dominant defect patterns=%zu\n",defs.size());
    // Five disjoint defects exhaust the allowed budget. After removing
    // a maximal defect matching, the unpaired residues are either all
    // 1, or at most two noncentral complementary residues.
    vector<unordered_map<W,W>> tab(19);
    tab[0][0]=1;
    for(int s=1;s<=18;++s)for(auto [prev,oldsig]:tab[s-1]){
        int last=0;for(int t=0;t<9;++t)if(get(prev,t))last=t;
        for(int t=last;t<9;++t){
            if(get(prev,t)==8)continue;
            W sig=oldsig;
            for(int u=0;u<9 && sig;++u)if(get(prev,u)){
                int label=(5*(t+u))%9;if(label==1)continue;
                W a=tab[s-2].at(prev-unit(u));
                for(;a;a&=a-1){
                    int j=inc[__builtin_ctzll(a)][label];
                    if(j<0){sig=0;break;}sig|=one<<j;
                }
            }
            if(sig)tab[s][prev+unit(t)]=sig;
        }
    }
    for(int yp=0;yp<2;++yp){
        map<tuple<W,int,int>,vector<W>> groups;
        for(int s=0;s<=18;++s)for(auto [w,sig]:tab[s])
            if(yp || !get(w,0))groups[{sig,s,get(w,1)}].push_back(w);
        vector<int> center;
        for(auto &[key,v]:groups){
            auto [sig,s,c]=key;center.push_back(c);C[yp].push_back({sig,s,move(v)});
        }
        map<pair<W,int>,int> lookup;
        for(int i=0;i<(int)C[yp].size();++i)for(int j=0;j<(int)C[yp].size();++j){
            auto &a=C[yp][i],&b=C[yp][j];int s=a.s+b.s;
            if(center[i]+center[j]>8 || s>29)continue;
            W sig=join(a.sig,b.sig);if(!sig)continue;
            auto [it,ins]=lookup.emplace(make_pair(sig,s),P[yp].size());
            if(ins)P[yp].push_back({sig,s,{},0});
            auto &p=P[yp][it->second];p.choices.emplace_back(i,j);
            p.count+=(I)a.data.size()*b.data.size();
        }
    }
    I count=0,checked=0,left=0;int maximum=0;
    for(auto &a:P[0])for(auto &b:P[1])if(join(a.sig,b.sig)){
        maximum=max(maximum,a.s+b.s);
        if(a.s+b.s!=29)continue;
        count+=a.count*b.count;
        for(auto [i,j]:a.choices)for(auto [k,l]:b.choices)
            for(W v:C[0][i].data)for(W w:C[0][j].data)if(capped(v,w,8))
                for(W x:C[1][k].data)for(W z:C[1][l].data)if(capped(x,z,8)){
                    ++checked;
                    if(!forces({v,w,x,z}) && ++left<=4)
                        printf("surviving parity counts: %llx %llx %llx %llx\n",v,w,x,z);
                }
    }
    printf("pure 8: maximum outsiders before noncentral height caps=%d; "
           "29-outsider profiles=%lld after caps=%lld after exact cancellation test=%lld\n",
           maximum,count,checked,left);
}
// Find components of the maximal-pairing exchange graph for smaller
// pure rows. Edges allow one arbitrary replaced label, or two replaced
// labels with their sum unchanged (even when no actual switch exists).
// Consequently ALL maximal pairing profiles of one point set belong
// to one component. This does not assume a common dominant label.
void graph(int b,int forbid){
    auto bad=exceptions(b,forbid);int n=bad.size();
    vector<int> pa(n);for(int i=0;i<n;++i)pa[i]=i;
    auto root=[&](int i){while(i!=pa[i])i=pa[i]=pa[pa[i]];return i;};
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){
        int k=0,sum=0;
        for(int t=0;t<9;++t){
            int d=get(bad[i],t)-get(bad[j],t);
            k+=max(0,d);sum+=t*d;
        }
        if(k==1 || (k==2 && sum%9==0))pa[root(i)]=root(j);
    }
    map<int,vector<W>> groups;for(int i=0;i<n;++i)groups[root(i)].push_back(bad[i]);
    map<tuple<int,int,int>,int> hist;
    for(auto &[i,G]:groups){
        int d1=b,d2=b;
        for(int a=0;a<9;++a)for(int e=a;e<9;++e){
            int d=0;for(W w:G)d=max(d,b-get(w,a)-(e==a?0:get(w,e)));
            d2=min(d2,d);if(e==a)d1=min(d1,d);
        }
        ++hist[{(int)G.size(),d1,d2}];
    }
    printf("b=%d forbidden-pair-length-mask=%x components (size, best one-label defects, "
           "best two-label defects):multiplicity",b,forbid);
    for(auto [key,v]:hist){auto [s,d1,d2]=key;printf(" (%d,%d,%d):%d",s,d1,d2,v);}
    puts("");
}
int main(){
    solve8();
    for(int b:{13,14,15})graph(b,(1<<7)|(1<<8));
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"pairs"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
