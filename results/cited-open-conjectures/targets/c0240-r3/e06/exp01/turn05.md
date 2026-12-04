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
#include <unordered_set>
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
array<vector<U>,30> jobs;
int necklace[29],pw[28];
void gen(int t,int p,U D,int sum){
    if(t==29){
        if(28%p==0 && sum%29==0){
            for(U x:{D,D|1u})if(pc(x)==24 || pc(x)==25) jobs[pc(x)].push_back(x);
        }
        return;
    }
    int x=pw[t-1],j=necklace[t-p];
    necklace[t]=j;gen(t+1,p,D|(U(j)<<x),sum+j*x);
    if(!j){necklace[t]=1;gen(t+1,t,D|(1u<<x),sum+x);}
}

W weights(U D){
    W w={{F,1}};
    for(U rem=D;rem;rem&=rem-1){
        U point=rem&-rem,mask=0;
        for(int t=0;t<N;++t) if(rot(D,t)&point) mask|=1u<<t;
        W nw=w;
        for(auto [m,c]:w) nw[m&mask]+=c;
        w.swap(nw);
    }
    return w;
}

// Each transfer is an integral feasible flow on an actual disjointness
// edge. Even an unfinished matching gives a certified upper bound.
I packing(const W& w,int k,int t){
    vector<Item> l,r;
    U b=1u<<t;
    for(auto [m,c]:w)if(pc(m)>=k){
        if(!(m&b)) l.emplace_back(m,c);
        U v=rot(m,t);
        if(!(v&1)) r.emplace_back(v,c);
    }
    auto cmp=[](Item a,Item b){
        if(a.second!=b.second)return a.second>b.second;
        return a.first<b.first;
    };
    sort(l.begin(),l.end(),cmp);sort(r.begin(),r.end(),cmp);
    I flow=0;
    int checks=0;
    size_t front=0;
    for(auto [x,c]:l){
        for(size_t j=front;j<r.size() && c;++j){
            if(++checks>3000000)return flow;
            auto &[y,v]=r[j];
            if(!(x&y) && v){
                I z=min(c,v);c-=z;v-=z;flow+=z;
                if(!v){
                    swap(r[front],r[j]);
                    ++front;
                }
            }
        }
        if(front==r.size())break;
    }
    return flow;
}
struct Stats{
    I classes=0,anchors=0,raw=0,cut=0,open=0,cuts=0;
    I worst_gap=0;
    U worst_D=0,worst_M=0;
    vector<pair<U,U>> unfinished;
};
void solve(U D,Stats& st){
    int d=pc(D);
    I lim=I(1)<<d;
    W w=weights(D);
    array<I,30> h{};
    I check=0;
    for(auto [m,c]:w){assert(m&1);h[pc(m)]+=c;check+=c;}
    assert(check==lim && h[N]==1);
    U unresolved=0;
    for(int k=3;k<=d;++k){
        I bound=0;
        for(int s=k;s<=N;++s){
            assert(N*h[s]%s==0);
            bound+=min(k*h[s],N*h[s]/s);
        }
        if(!h[k]||bound<=lim)continue;
        assert(k<=5);
        // bad[T] is the number of holes witnessed on T but with fewer
        // than k witnesses in total. Only T containing 0 are stored.
        W bad;
        vector<U> anchors;
        for(auto [m,c]:w){
            if(pc(m)<k){
                U rest=m^1u;
                for(U q=rest;;q=(q-1)&rest){
                    bad[q|1u]+=c;
                    if(!q)break;
                }
            }else if(pc(m)==k){
                bool rep=true;
                for(int t=1;t<N && rep;++t)rep=rot(m,t)>=m;
                if(rep) anchors.push_back(m);
            }
        }
        array<I,15> pack;
        pack.fill(-1);
        for(U M:anchors){
            ++st.anchors;
            // Exact size of the eligible pool by inclusion-exclusion over
            // the shifts of M, counting each distinct hole just once.
            I total=0;
            for(U q=M;q;q=(q-1)&M){
                U J=F;
                for(U t=q;t;t&=t-1)J&=rot(D,lo(t));
                U normalized=q>>lo(q);
                I g=(I(1)<<pc(J))-bad[normalized];
                assert(g>=0);
                total+=(pc(q)&1)?g:-g;
            }
            if(total<=lim){++st.raw;continue;}
            I saving=0;
            for(U a=M;a && total-saving>lim;a&=a-1){
                for(U b=a&(a-1);b && total-saving>lim;b&=b-1){
                    int t=lo(b)-lo(a);t=min(t,N-t);
                    if(pack[t]<0){pack[t]=packing(w,k,t);++st.cuts;}
                    saving=max(saving,pack[t]);
                }
            }
            if(total-saving<=lim){++st.cut;continue;}
            ++st.open;unresolved|=1u<<k;
            if(total-saving-lim>st.worst_gap){
                st.worst_gap=total-saving-lim;st.worst_D=D;st.worst_M=M;
            }
        }
    }
    if(unresolved)st.unfinished.emplace_back(D,unresolved);
    ++st.classes;
}
int main(){
    jobs[10]={1047552,8376320};
    jobs[11]={36350632,76730953};
    jobs[12]={308595849,2096640};
    jobs[13]={76995145,201310208};
    jobs[14]={25164800,4194048};
    jobs[15]={230070857,79092553};
    jobs[16]={8388480,528613121};
    jobs[17]={100662784,95869801};
    jobs[18]={532807553,16777152};
    jobs[19]={330546105,226154413};
    jobs[20]={33554400,393141721};
    jobs[21]={536870528,233696749};
    jobs[22]={536870529,436139961,67108848};
    jobs[23]={536412137,536346592,536869345,536854465,503184873,536869705,
        535674857,100663273,536870425,536150001,528416121,534706041,134143993,
        536864752,251658224,535289841,67108849,369098736,486539192,117440473,
        532658681,536534957,234807277,535625708,536199141,536870213,528457701,
        226492333,234745837,385728493,535690605,233831917,257949373,266202877,
        265812733};
    int x=1;for(int &v:pw){v=x;x=2*x%N;}
    gen(1,1,0,0);
    assert(jobs[24].size()==150 && jobs[25].size()==33);
    auto start=chrono::steady_clock::now();
    for(int d=10;d<=25;++d){
        Stats s;
        for(U D:jobs[d]){
            assert(pc(D)==d);
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
            solve(D,s);
        }
        assert(s.anchors==s.raw+s.cut+s.open);
        cout<<"d "<<d<<" classes "<<s.classes<<"/"<<jobs[d].size()
            <<" anchors "<<s.anchors<<" exact_pool_pruned "<<s.raw
            <<" matching_pruned "<<s.cut<<" pair_packings "<<s.cuts
            <<" unresolved_anchors "<<s.open<<" unresolved_classes "<<s.unfinished.size()
            <<" worst_remaining_upper_excess "<<s.worst_gap
            <<" worst_D:M "<<s.worst_D<<":"<<s.worst_M<<" unfinished_D:kbits";
        for(auto [D,r]:s.unfinished)cout<<" "<<D<<":"<<r;
        cout<<endl;
        if(s.classes!=I(jobs[d].size()))break;
    }
}
"""
with TemporaryDirectory(prefix="anchored29_") as tmp:
    path = Path(tmp)
    (path / "main.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "main.cpp", "-o", "main"],
                   cwd=path, check=True, timeout=30)
    subprocess.run([str(path / "main")], cwd=path, check=True, timeout=265)
```
