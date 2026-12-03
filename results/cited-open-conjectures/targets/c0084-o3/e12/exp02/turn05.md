```python
import subprocess, tempfile
from pathlib import Path

H = "01212"*9+"1"
C = ((2,-3,-1),(-1,2,-1),(-1,-3,2))
# Entrywise product of absolute simple-reflection matrices bounds every subword:
# each absolute matrix dominates the identity. A transformed Cartan column
# is bounded by 3 times this bound; deletion displacements by twice the bound.
bound = [1]*3
for i in map(int,H):
    bound = [v if j==i else v+abs(C[i][j])*bound[i] for j,v in enumerate(bound)]
assert 10*max(bound) < 2**63
print("integer bound",bound,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=array<int64_t,3>;
using U=uint64_t;
using I=uint32_t;
const P E{1,1,1};
const P C[3]={{2,-3,-1},{-1,2,-1},{-1,-3,2}};
const string H="0121201212012120121201212012120121201212012121";
const int L=46,D=10;
P step(P v,int i){
    auto k=v[i];
    for(int j=0;j<3;j++) v[j]-=k*C[i][j];
    return v;
}
inline U mix(U x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL; return x^(x>>31);
}
inline U hashp(const P& v){
    return mix(U(v[0])*0x9e3779b97f4a7c15ULL+
               U(v[1])*0xd6e8feb86659fd93ULL+U(v[2])*0x632be59bd9b4e019ULL);
}
struct Node{P v; U w;};
struct Table{
    vector<Node> a;
    vector<I> tab;
    array<I,D+2> off{};
    void capacity(size_t n){
        size_t k=2; while(k*7<n*10) k*=2;
        tab.assign(k,0); a.reserve(n);
    }
    void add(const P& v,U w){
        size_t mask=tab.size()-1, p=hashp(v)&mask;
        while(I t=tab[p]){
            if(a[t-1].v==v) return;
            p=(p+1)&mask;
        }
        assert(a.size()<UINT32_MAX);
        tab[p]=a.size()+1; a.push_back({v,w});
    }
    I lookup(const P& v)const{
        size_t mask=tab.size()-1,p=hashp(v)&mask;
        while(I t=tab[p]){
            if(a[t-1].v==v) return t-1;
            p=(p+1)&mask;
        }
        return UINT32_MAX;
    }
};
string text(U mask){
    string s;
    for(int j=0;j<L;j++) if(mask>>j&1) s+=H[j];
    return s;
}
P prod(U w){
    P v=E;
    while(w){
        int j=__builtin_ctzll(w); w&=w-1; v=step(v,H[j]-'0');
    }
    return v;
}
bool le(P v,U w){
    while(w){
        int j=63-__builtin_clzll(w); w^=U(1)<<j; int i=H[j]-'0';
        if(v[i]<0) v=step(v,i);
    }
    return v==E;
}
int main(){
    assert(H.size()==L);
    auto begin=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
    Table a; a.capacity(1); a.add(E,0); a.off.fill(1); a.off[0]=0;
    for(int j=0;j<L;j++){
        Table b; b.capacity(2*a.a.size()); int i=H[j]-'0';
        for(int d=0;d<=D;d++){
            b.off[d]=b.a.size();
            for(I k=a.off[d];k<a.off[d+1];k++){
                const auto& n=a.a[k];
                if(n.v[i]>0) b.add(step(n.v,i),n.w|(U(1)<<j));
            }
            if(d) for(I k=a.off[d-1];k<a.off[d];k++) b.add(a.a[k].v,a.a[k].w);
        }
        b.off[D+1]=b.a.size();
        a=move(b);
        if(j>=35 && ((j+1)%5==0||j+1==L))
            cout<<"prefix "<<j+1<<" nodes "<<a.a.size()<<" seconds "<<sec()<<endl;
    }
    I N=a.a.size();
    vector<uint8_t> dep(N);
    cout<<"46-parent layer sizes:";
    for(int d=0;d<=D;d++){
        cout<<" "<<a.off[d+1]-a.off[d];
        fill(dep.begin()+a.off[d],dep.begin()+a.off[d+1],d);
    }
    cout<<endl;
    vector<I> off(N+1),edges;
    edges.reserve(size_t(a.off[D])*18);
    for(I y=0;y<a.off[D];y++){
        off[y]=edges.size();
        auto &n=a.a[y]; U m=n.w;
        array<int64_t,L> pairings;
        P v=E;
        while(m){
            int j=__builtin_ctzll(m); m&=m-1;
            int i=H[j]-'0'; pairings[j]=v[i]; assert(v[i]>0);
            v=step(v,i);
        }
        assert(v==n.v);
        P B[3]={C[0],C[1],C[2]}; m=n.w;
        while(m){
            int j=63-__builtin_clzll(m); m^=U(1)<<j;
            int i=H[j]-'0'; P b=B[i],u=v; auto k=pairings[j];
            for(int t=0;t<3;t++) u[t]+=k*b[t];
            if(y%9973==0) assert(u==prod(n.w^(U(1)<<j)));
            I x=a.lookup(u);
            if(x!=UINT32_MAX){
                assert(dep[x]>dep[y] && ((dep[x]-dep[y])%2==1));
                edges.push_back(x);
            }
            for(int s=0;s<3;s++) for(int t=0;t<3;t++) B[s][t]-=C[s][i]*b[t];
        }
        if(y%9973==0){
            vector<I> z(edges.begin()+off[y],edges.end()); sort(z.begin(),z.end());
            assert(adjacent_find(z.begin(),z.end())==z.end());
        }
    }
    assert(edges.size()<UINT32_MAX);
    fill(off.begin()+a.off[D],off.end(),edges.size());
    a.tab.clear(); a.tab.shrink_to_fit();
    cout<<"upper-window downward edges "<<edges.size()<<" seconds "<<sec()<<endl;

    // For one cut, every retained vertex below it has a saturated chain from it;
    // all upper neighbors (of arbitrary rise) are in the window. Accumulate exact
    // upward counts, and separately propagate positive-above only through covers.
    vector<I> up(N);
    vector<uint8_t> positiveAbove(N),mindet(N);
    using Key=array<int,3>;
    map<Key,U> counts,base36;
    map<Key,string> examples;
    for(I w=0;w<a.off[3];w++){
        fill(up.begin(),up.end(),0);
        fill(positiveAbove.begin(),positiveAbove.end(),0);
        fill(mindet.begin(),mindet.end(),0);
        int wd=dep[w];
        for(I y=w;y<N;y++){
            if(!up[y] && y!=w) continue;
            int d=dep[y], q=int(up[y])+wd-d; assert(q>=0);
            if((y+1)%100003==0) assert(le(a.a[y].v,a.a[w].w));
            int category=q? -1 : !positiveAbove[y]? 0 : mindet[y]? mindet[y] : -2;
            counts[{wd,category,0}]++;
            if(d==D) base36[{wd,category,0}]++;
            if(category>1 && !examples.count({wd,category,0}))
                examples[{wd,category,0}]=text(a.a[w].w)+" "+text(a.a[y].w);
            if(category==-2){
                cout<<"HIT (6,3,6), J empty: top "<<text(a.a[w].w)<<" x "<<text(a.a[y].w)
                    <<" base degree "<<L-wd<<endl;
                bool found=false;
                for(I z=w;z<y;z++) if(z==w||up[z]){
                    int dz=L-dep[z]+int(up[z]);
                    if(find(edges.begin()+off[z],edges.begin()+off[z+1],y)!=edges.begin()+off[z+1])
                        cout<<"neighbor "<<text(a.a[z].w)<<" degree "<<dz<<endl;
                    if(!found && dz>L-wd && le(a.a[y].v,a.a[z].w)){
                        cout<<"positive z "<<text(a.a[z].w)<<" degree "<<dz<<endl; found=true;
                    }
                }
                assert(found); return 0;
            }
            for(I p=off[y];p<off[y+1];p++){
                I z=edges[p]; up[z]++;
                int rise=dep[z]-d;
                if(q && (!mindet[z]||rise<mindet[z])) mindet[z]=rise;
                if(rise==1 && (q||positiveAbove[y])) positiveAbove[z]=1;
            }
        }
        if(w==0||w==a.off[2]-1||(w+1)%50==0||w==a.off[3]-1){
            cout<<"finished "<<w+1<<" of "<<a.off[3]<<" cut tops, seconds "<<sec()<<endl;
            if(w==0||w==a.off[2]-1||w==a.off[3]-1){
                for(auto [k,v]:counts) if(k[0]==wd)
                    cout<<"depth "<<wd<<" category "<<k[1]<<" all "<<v
                        <<" length36 "<<base36[k]<<endl;
            }
        }
    }
    for(auto &p:examples) cout<<"noncover example depth "<<p.first[0]<<" min rise "
        <<p.first[1]<<" w,x "<<p.second<<endl;
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/'scan.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','-o',str(p/'scan'),str(p/'scan.cpp')],check=True)
    subprocess.run([str(p/'scan')],check=True)
```
