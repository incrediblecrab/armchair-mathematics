```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;
constexpr int N=29;
constexpr U F=(1u<<N)-1;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U rot(U x,int t){return ((x<<t)&F)|(x>>(N-t));}
using W=unordered_map<U,I>;
using Item=pair<U,I>;
W weights(U D){
    W w={{F,1}};
    for(U rem=D;rem;rem&=rem-1){
        U b=rem&-rem,p=0;
        for(int t=0;t<N;++t) if(rot(D,t)&b)p|=1u<<t;
        W nw=w;
        for(auto [m,c]:w)nw[m&p]+=c;
        w.swap(nw);
    }
    return w;
}
struct Node{int l=-1,r=-1;U common;I cap;};
struct Trie{
    vector<Node> tree;
    int build(const vector<Item>& r,int b,int e){
        int u=tree.size();tree.push_back({});
        if(b+1==e){tree[u].common=r[b].first;tree[u].cap=r[b].second;return u;}
        U bit=1u<<(31-__builtin_clz(r[b].first^r[e-1].first));
        int m=lower_bound(r.begin()+b,r.begin()+e,Item(r[e-1].first&-bit,0))-r.begin();
        assert(b<m && m<e);
        int l=build(r,b,m),v=build(r,m,e);
        tree[u]={l,v,tree[l].common&tree[v].common,tree[l].cap+tree[v].cap};
        return u;
    }
    I take(int i,U x,I need){
        auto &v=tree[i];
        if(!need || (x&v.common) || !v.cap)return 0;
        I s;
        if(v.l<0)s=min(need,v.cap);
        else{
            s=take(v.r,x,need);
            if(s<need)s+=take(v.l,x,need-s);
            v.common=tree[v.l].common&tree[v.r].common;
        }
        v.cap-=s;
        if(!v.cap)v.common=F;
        return s;
    }
};
I flow(const W& w,int k,int t){
    vector<Item> l,r;
    U b=1u<<t;
    I lc=0,rc=0;
    for(auto [m,c]:w)if(pc(m)>=k){
        if(!(m&b)){l.emplace_back(m,c);lc+=c;}
        U v=rot(m,t);
        if(!(v&1)){r.emplace_back(v,c);rc+=c;}
    }
    assert(rc==lc);
    sort(l.begin(),l.end(),[](Item a,Item b){
        if(pc(a.first)!=pc(b.first))return pc(a.first)>pc(b.first);
        if(a.second!=b.second)return a.second>b.second;
        return a.first<b.first;
    });
    sort(r.begin(),r.end());
    I f=0;
    if(!r.empty()){
        Trie tr;tr.tree.reserve(2*r.size());
        tr.build(r,0,r.size());
        for(auto [m,c]:l)f+=tr.take(0,m,c);
        assert(tr.tree[0].cap+f==rc);
    }
    return f;
}
struct Graph{U edges;array<uint8_t,32> load{};};
array<vector<Graph>,6> graphs;
void init(){
    for(int k=3;k<=5;++k){
        int e=k*(k-1)/2;
        for(U g=1;g<1u<<e;++g){
            Graph G;G.edges=g;
            for(int q=1;q<(1<<k);++q){
                for(int a=0,i=0;a<k;++a)for(int b=a+1;b<k;++b,++i)
                    if((g>>i)&((q>>a)^(q>>b))&1)++G.load[q];
            }
            graphs[k].push_back(G);
        }
        sort(graphs[k].begin(),graphs[k].end(),[](const Graph& x,const Graph& y){
            return pc(x.edges)>pc(y.edges) || (pc(x.edges)==pc(y.edges)&&x.edges<y.edges);
        });
    }
}
struct Stats{I anchors=0,raw=0,single=0,multi=0,open=0;};
void solve(U D,Stats& st){
    int d=pc(D);
    I lim=I(1)<<d;
    W w=weights(D);
    array<I,30> h{};
    for(auto [m,c]:w){h[pc(m)]+=c;assert(m&1);}
    assert(accumulate(h.begin(),h.end(),I(0))==lim);
    int ap=0;
    for(int t=1;t<N && !ap;++t){
        U i=0;
        for(int j=0;j<d;++j)i|=1u<<((t*j)%N);
        for(int z=0;z<N;++z)if(rot(i,z)==D){ap=t;break;}
    }
    array<int,6> openk{};
    I localmulti=0;
    vector<U> examples;
    for(int k=3;k<=d;++k){
        I bound=0;
        for(int s=k;s<=N;++s)bound+=min(k*h[s],N*h[s]/s);
        if(!h[k]||bound<=lim)continue;
        assert(k<=5);
        W bad;vector<U> anchors;
        for(auto [m,c]:w){
            if(pc(m)<k){
                U rest=m^1u;
                for(U q=rest;;q=(q-1)&rest){bad[q|1u]+=c;if(!q)break;}
            }else if(pc(m)==k){
                bool rep=true;
                for(int t=1;t<N && rep;++t)rep=rot(m,t)>=m;
                if(rep)anchors.push_back(m);
            }
        }
        sort(anchors.begin(),anchors.end());
        array<I,15> pack;pack.fill(-1);
        for(U M:anchors){
            ++st.anchors;
            vector<int> bits;
            for(U a=M;a;a&=a-1)bits.push_back(lo(a));
            int Q=1<<k;
            array<U,32> expand{},J{};
            array<I,32> cap{};
            J[0]=F;
            for(int q=1;q<Q;++q){
                int j=bits[lo(q)],s=q&(q-1);
                expand[q]=expand[s]|(1u<<j);
                J[q]=J[s]&rot(D,j);
                cap[q]=(I(1)<<pc(J[q]))-bad[expand[q]>>lo(expand[q])];
            }
            // Mobius inversion: cap[q] is now the exact number of eligible
            // holes with projection exactly q on this anchor.
            for(int j=0;j<k;++j)for(int q=1;q<Q;++q)
                if(!(q>>j&1))cap[q]-=cap[q|(1<<j)];
            I total=0;
            for(int q=1;q<Q;++q){assert(cap[q]>=0);total+=cap[q];}
            if(total<=lim){++st.raw;continue;}
            I budget=total-lim-1;
            array<I,10> f{};
            bool proved=false;
            for(int a=0,i=0;a<k && !proved;++a)
                for(int b=a+1;b<k && !proved;++b,++i){
                    int t=bits[b]-bits[a];t=min(t,N-t);
                    if(pack[t]<0)pack[t]=flow(w,k,t);
                    f[i]=pack[t];
                    if(f[i]>budget){++st.single;proved=true;}
                }
            if(proved)continue;
            for(const auto& G:graphs[k]){
                if(pc(G.edges)<2)break;
                I debt=0;
                for(U g=G.edges;g;g&=g-1)debt+=f[lo(g)];
                // Each omitted hole can pay at most once to each cut
                // separating its projection. Compute the largest total
                // charge payable by at most 'budget' distinct omissions.
                array<I,11> bins{};
                for(int q=1;q<Q;++q) bins[G.load[q]]+=cap[q];
                I left=budget,pay=0;
                for(int j=10;j>=1 && left;--j){
                    I use=min(left,bins[j]);left-=use;pay+=j*use;
                }
                if(debt>pay){
                    if(!ap && localmulti==0 && D==532676585){
                        cout<<"REPLAY D "<<D<<" M "<<M<<" k "<<k
                            <<" pool "<<total<<" budget "<<budget
                            <<" edge_bits "<<G.edges<<" ordered_pair_flows";
                        for(int i=0;i<k*(k-1)/2;++i)cout<<" "<<f[i];
                        cout<<" projection_capacities";
                        for(int q=1;q<Q;++q)cout<<" "<<cap[q];
                        cout<<" required_charge "<<debt<<" maximum_payable "<<pay<<endl;
                    }
                    ++st.multi;++localmulti;proved=true;break;
                }
            }
            if(!proved){
                ++st.open;++openk[k];
                if(examples.size()<5)examples.push_back(M);
            }
        }
    }
    cout<<"D "<<D<<" d "<<d<<" progression_step "<<ap<<" joint_cuts_pruned "<<localmulti
        <<" unresolved_k3/k4/k5 "<<openk[3]<<"/"<<openk[4]<<"/"<<openk[5]<<" example_M";
    for(U m:examples)cout<<" "<<m;
    cout<<endl;
}
int main(){
    init();
    vector<U> ds={233696749,67108848,265812733,134217720,
        532676585,536608505,536804345,528482289,535822265,536850425,536346489,
        536739321,134217721,534773721,469762040,534773733,536608685,520093676,
        536346573,536739693,536853485,234881005,335544301,536860653,
        536854205,486539005,536862333,266338045,535822076,519897085,528154621,
        536805213,268361725,201326581,503316468,260046781,268300285};
    Stats st;
    auto start=chrono::steady_clock::now();
    for(U D:ds){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
        solve(D,st);
    }
    assert(st.anchors==st.raw+st.single+st.multi+st.open);
    cout<<"anchors "<<st.anchors<<" raw "<<st.raw<<" single "<<st.single
        <<" joint "<<st.multi<<" unresolved "<<st.open<<endl;
}
"""
with TemporaryDirectory(prefix="joint29_") as tmp:
    path = Path(tmp)
    (path / "main.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "main.cpp", "-o", "main"],
                   cwd=path, check=True, timeout=30)
    subprocess.run([str(path / "main")], cwd=path, check=True, timeout=265)
```
