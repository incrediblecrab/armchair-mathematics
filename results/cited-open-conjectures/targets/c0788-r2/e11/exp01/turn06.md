```python
import os, subprocess, tempfile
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
using C=array<int,9>;
constexpr unsigned ALL=(1u<<18)-1;
constexpr W ONE=1;
int get(W x,int t){return (x>>(4*t))&15;}
W unit(int t){return ONE<<(4*t);}
unsigned rot(unsigned m,int t){return ((m<<t)&ALL)|(m>>(18-t));}
set<W> allowed;
map<W,int> id;
vector<W> patterns;
int plus1[64][9],joinidx[64][64];
map<pair<W,W>,W> cache;

// A signature records every possible multiset of non-dominant pair labels
// of disjoint pairs, not just those of a single preferred pairing.
W join(W a,W b){
    if(a>b)swap(a,b);
    auto key=make_pair(a,b);
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    W r=0;
    for(W x=a;x;x&=x-1)for(W y=b;y;y&=y-1){
        int j=joinidx[__builtin_ctzll(x)][__builtin_ctzll(y)];
        if(j<0)return cache[key]=0;
        r|=ONE<<j;
    }
    return cache[key]=r;
}
struct CellGroup { W sig; int size,center; vector<W> cells; };
struct PairGroup { W sig; int size; I count=0; vector<pair<int,int>> choices; };
vector<CellGroup> cg[2];
vector<PairGroup> pg[2];
bool cap(W a,W b){
    for(int t=0;t<9;++t)if(get(a,t)+get(b,t)>9)return false;
    return true;
}
bool forces(const array<W,4>& cells){
    unsigned d[18][2]{};d[0][0]=1;
    for(int i=0;i<4;++i)for(int t=0;t<9;++t){
        int y=t+9*((t%2)!=(i/2)),r=i%2;
        for(int p=0;p<get(cells[i],t);++p){
            for(int k=17;k>0;--k)for(int e=0;e<2;++e)
                d[k][e]|=rot(d[k-1][e^r],y);
            for(int k=10;k<=17;++k)if(d[k][0]&1)return true;
        }
    }
    return false;
}
int main(){
    for(int b:{12,13,14}){
        C p{};int bad=0,with1=0,minlead=b,mingap=b;
        auto rec=[&](auto&&self,int t,int rem,array<unsigned,9>d)->void{
            if(!rem){
                ++bad;C q=p;sort(q.rbegin(),q.rend());
                minlead=min(minlead,q[0]);mingap=min(mingap,q[0]-q[1]);
                int dom=max_element(p.begin(),p.end())-p.begin();
                assert(dom%3!=0 && q[0]>=b-4 && q[0]>q[1]);
                if(dom!=1)return;
                ++with1;
                auto down=[&](auto&&sub,int j,W w)->void{
                    if(j==9){allowed.insert(w);return;}
                    for(int i=0;i<=(j==1?0:p[j]);++i)sub(sub,j+1,w+i*unit(j));
                };
                down(down,0,0);return;
            }
            if(t==9)return;
            for(int a=0;a<=rem;++a){
                p[t]=a;self(self,t+1,rem-a,d);
                for(int k=8;k>0;--k)
                    d[k]|=((d[k-1]<<t)&511u)|(d[k-1]>>(9-t));
                if((d[5]|d[6]|d[7]|d[8])&1)break;
            }
            p[t]=0;
        };
        array<unsigned,9>d{};d[0]=1;rec(rec,0,b,d);
        printf("b=%d exceptional=%d dominant-1=%d minimum lead=%d minimum gap=%d\n",
               b,bad,with1,minlead,mingap);
    }
    // All maximal within-cell pairings are connected by switching two
    // pairs or switching one pair with the unmatched vertex of an odd cell.
    // The dominant label cannot change: each of two putative dominant
    // labels would occupy >=b-4 pairs in one list, and at least b-6 of
    // the first label remain in the second, with (b-4)+(b-6)>b.
    // Normalize this common unit to 1 by scaling height.
    assert(allowed.size()<64);
    for(W p:allowed){id[p]=patterns.size();patterns.push_back(p);}
    auto idx=[](W w){auto it=id.find(w);return it==id.end()?-1:it->second;};
    for(size_t i=0;i<patterns.size();++i){
        for(int t=0;t<9;++t)plus1[i][t]=idx(patterns[i]+unit(t));
        for(size_t j=0;j<patterns.size();++j)joinidx[i][j]=idx(patterns[i]+patterns[j]);
    }
    printf("Downward-closed defect patterns after normalization: %zu\n",patterns.size());
    // Enumerate a single parity cell by its counts at y mod 9. Any
    // matching of non-1 pairs has at most four edges. Its unmatched
    // vertices, if it is maximal, are either all central or at most two
    // complementary noncentral vertices. Thus cell size <= 8+9.
    vector<unordered_map<W,W>> tab(18);
    tab[0][0]=ONE;
    for(int s=1;s<=17;++s)for(auto [prev,oldsig]:tab[s-1]){
        int last=0;for(int t=0;t<9;++t)if(get(prev,t))last=t;
        for(int t=last;t<9;++t){
            if(get(prev,t)==9)continue;
            W sig=oldsig;
            for(int u=0;u<9 && sig;++u)if(get(prev,u)){
                int label=(5*(t+u))%9;if(label==1)continue;
                auto it=tab[s-2].find(prev-unit(u));
                if(it==tab[s-2].end()){sig=0;break;}
                for(W z=it->second;z;z&=z-1){
                    int j=plus1[__builtin_ctzll(z)][label];
                    if(j<0){sig=0;break;}
                    sig|=ONE<<j;
                }
            }
            if(sig)tab[s][prev+unit(t)]=sig;
        }
    }
    for(int yp=0;yp<2;++yp){
        map<tuple<W,int,int>,vector<W>> groups;
        for(int s=0;s<=17;++s)for(auto [key,sig]:tab[s]){
            if(!yp && get(key,0))continue; // height 0 is the marked row
            groups[{sig,s,get(key,1)}].push_back(key);
        }
        for(auto &[key,v]:groups){
            auto [sig,s,c]=key;cg[yp].push_back({sig,s,c,move(v)});
        }
        map<pair<W,int>,int> lookup;
        for(int i=0;i<(int)cg[yp].size();++i)for(int j=0;j<(int)cg[yp].size();++j){
            auto &a=cg[yp][i],&b=cg[yp][j];int s=a.size+b.size;
            if(s>28 || a.center+b.center>9)continue;
            W sig=join(a.sig,b.sig);if(!sig)continue;
            auto [it,ins]=lookup.emplace(make_pair(sig,s),pg[yp].size());
            if(ins)pg[yp].push_back({sig,s,0,{}});
            auto &p=pg[yp][it->second];
            p.choices.emplace_back(i,j);p.count+=(I)a.cells.size()*b.cells.size();
        }
        printf("height parity %d: cell-signature groups=%zu compatible pair groups=%zu\n",
               yp,cg[yp].size(),pg[yp].size());
    }
    I howmany=0;
    int maxsize=0;
    for(auto &a:pg[0])for(auto &b:pg[1])if(join(a.sig,b.sig)){
        maxsize=max(maxsize,a.size+b.size);
        if(a.size+b.size==28)howmany+=a.count*b.count;
    }
    printf("Maximum outsider count with only central height caps: %d; "
           "28-outsider labeled parity profiles before other height caps: %lld\n",maxsize,howmany);
    fflush(stdout);
    if(howmany>15000000)return 0;
    I checked=0,left=0;
    for(auto &a:pg[0])for(auto &b:pg[1])if(a.size+b.size==28 && join(a.sig,b.sig)){
        for(auto [i,j]:a.choices)for(auto [k,l]:b.choices)
            for(W v:cg[0][i].cells)for(W w:cg[0][j].cells)if(cap(v,w))
                for(W x:cg[1][k].cells)for(W z:cg[1][l].cells)if(cap(x,z)){
                    ++checked;
                    if(!forces({v,w,x,z})){
                        if(++left<=5)printf("Unresolved (hex nibble t=count at y mod 9=t): %llx %llx %llx %llx\n",v,w,x,z);
                    }
                }
    }
    printf("Actual height caps: %lld; no length-10..17 cancelling outsider selection: %lld\n",
           checked,left);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"paritycells")
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
