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
        U sep=(r[e-1].first&-bit);
        int m=lower_bound(r.begin()+b,r.begin()+e,Item(sep,0))-r.begin();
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
struct PairCut{I possible=-1,flow=-1;};
PairCut packing(const W& w,int k,int t){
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
    return {lc,f};
}
struct Stats{I A=0,raw=0,cut=0,hard=0,evenperfect=0,pairs=0,tight=0;};
void solve(U D,Stats& st){
    int d=pc(D);
    I lim=I(1)<<d;
    W w=weights(D);
    array<I,30> h{};
    I check=0;
    for(auto [m,c]:w){h[pc(m)]+=c;check+=c;assert(m&1);}
    assert(check==lim);
    int ap=0;
    for(int t=1;t<N && !ap;++t){
        U i=0;
        for(int j=0;j<d;++j)i|=1u<<((t*j)%N);
        for(int z=0;z<N;++z)if(rot(i,z)==D){ap=t;break;}
    }
    I unresolved=0,impossible=0,maxgap=0,rawgap=0;
    U worst=0,ks=0;
    array<int,6> openk{};
    for(int k=3;k<=5;++k){
        I bound=0;
        for(int s=k;s<=N;++s)bound+=min(k*h[s],N*h[s]/s);
        if(!h[k]||bound<=lim)continue;
        W bad;
        vector<U> anchors;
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
        array<PairCut,15> pack;
        for(U M:anchors){
            ++st.A;
            I total=0;
            for(U q=M;q;q=(q-1)&M){
                U J=F;
                for(U v=q;v;v&=v-1)J&=rot(D,lo(v));
                I g=(I(1)<<pc(J))-bad[q>>lo(q)];
                assert(g>=0);
                total+=(pc(q)&1)?g:-g;
            }
            if(total<=lim){++st.raw;continue;}
            I saving=0,bestpossible=0;
            for(U a=M;a && total-saving>lim;a&=a-1)
                for(U b=a&(a-1);b && total-saving>lim;b&=b-1){
                    int t=lo(b)-lo(a);t=min(t,N-t);
                    if(pack[t].flow<0){
                        pack[t]=packing(w,k,t);++st.pairs;
                        if(pack[t].possible==pack[t].flow)++st.tight;
                    }
                    saving=max(saving,pack[t].flow);
                    bestpossible=max(bestpossible,pack[t].possible);
                }
            if(total-saving<=lim){++st.cut;continue;}
            ++st.hard;++unresolved;++openk[k];ks|=1u<<k;
            if(total-bestpossible>lim){++st.evenperfect;++impossible;}
            if(total-saving-lim>maxgap){
                maxgap=total-saving-lim;worst=M;rawgap=total-lim;
            }
        }
    }
    cout<<"D "<<D<<" d "<<d<<" progression_step "<<ap<<" local_mask_count "<<w.size()
        <<" open_anchors "<<unresolved<<" open_k3/k4/k5 "<<openk[3]<<"/"<<openk[4]<<"/"<<openk[5]
        <<" open_even_perfect "<<impossible<<" worst_anchor "<<worst
        <<" worst_raw_excess "<<rawgap<<" after_flow "<<maxgap<<"\n";
}
int main(){
    vector<U> ds={233696749,67108848,265812733,134217720,
        532676585,536608505,536804345,528482289,535822265,536850425,536346489,
        536739321,134217721,534773721,469762040,534773733,536608685,520093676,
        536346573,536739693,536853485,234881005,335544301,536860653,5340,
        536854205,486539005,536862333,266338045,535822076,519897085,528154621,
        536805213,268361725,201326581,503316468,260046781,268300285};
    ds.erase(find(ds.begin(),ds.end(),5340));
    assert(ds.size()==37);
    Stats st;
    auto start=chrono::steady_clock::now();
    for(U D:ds){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
        solve(D,st);cout.flush();
    }
    assert(st.A==st.raw+st.cut+st.hard);
    cout<<"anchors "<<st.A<<" raw_pruned "<<st.raw<<" flow_pruned "<<st.cut
        <<" open "<<st.hard<<" open_even_perfect "<<st.evenperfect
        <<" computed_flows "<<st.pairs<<" proved_maximum_flows "<<st.tight<<endl;
}
"""
with TemporaryDirectory(prefix="match29_") as tmp:
    path = Path(tmp)
    (path / "main.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "main.cpp", "-o", "main"],
                   cwd=path, check=True, timeout=30)
    subprocess.run([str(path / "main")], cwd=path, check=True, timeout=265)
```
