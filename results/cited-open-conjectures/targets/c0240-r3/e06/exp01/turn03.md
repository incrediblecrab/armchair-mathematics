```python
from pathlib import Path
import shutil
import subprocess

work = Path("/tmp/z29cuts_pb79nptq")
assert (work / "remaining.tsv").is_file()
src = r"""
#include "base.hpp"
#include <numeric>
using Hist = array<I,30>;

vector<pair<U,I>> half(const vector<U>& points,int begin,int end){
    vector<U> words(1u<<(end-begin),F);
    for(int j=begin;j<end;++j){
        unsigned bit=1u<<(j-begin);
        for(unsigned h=0;h<bit;++h) words[bit+h]=words[h]&points[j];
    }
    sort(words.begin(),words.end());
    vector<pair<U,I>> counts;
    for(U x:words){
        if(!counts.empty() && counts.back().first==x) ++counts.back().second;
        else counts.emplace_back(x,1);
    }
    return counts;
}
Hist exact_hist(U D,int d){
    vector<U> points;
    for(U rem=D;rem;rem&=rem-1){
        U b=rem&-rem,w=0;
        for(int t=0;t<N;++t) if(rot(D,t)&b) w|=1u<<t;
        points.push_back(w);
    }
    auto L=half(points,0,d/2),R=half(points,d/2,d);
    vector<U> masks;
    vector<I> weights;
    for(auto [m,c]:R){masks.push_back(m);weights.push_back(c);}
    bool unit=all_of(weights.begin(),weights.end(),[](I c){return c==1;});
    Hist h{};
    for(auto [m,c]:L){
        Hist row{};
        if(unit){
            for(U v:masks) ++row[pc(v&m)];
        }else{
            for(size_t j=0;j<masks.size();++j) row[pc(m&masks[j])]+=weights[j];
        }
        for(int s=1;s<=N;++s) h[s]+=c*row[s];
    }
    assert(accumulate(h.begin(),h.end(),I(0))==(I(1)<<d));
    for(int s=1;s<=N;++s) assert(N*h[s]%s==0);
    return h;
}

// If an actual smallest mask is {a,b}, let J=(D+a) intersect (D+b).
// J's mask is exactly {a,b}: it contains the anchor hole and both shifts
// witness J. Pair each a-only hole X union E (X subset J, E nonempty
// outside J) with the b-only hole (J\X) union phi(E), where phi is any
// bijection between the exclusive coordinates of the two cubes. This
// is a perfect matching of conflicts: the union contains J but fits
// neither cube. Thus this entire two-shift cut costs 2^d-2^|J|, and the
// optimum including both-shift holes is exactly 2^d even before imposing
// the minimum-size restriction. No singleton or two-bit anchor can win.
int main(){
    init();
    ifstream in("remaining.tsv");
    ofstream out("after_hist.tsv");
    assert(in && out);
    int d,evaluated;
    U D;
    I orbit;
    struct Rec{int d;U D;I orbit;};
    array<vector<Rec>,30> jobs;
    while(in>>d>>D>>orbit>>evaluated)
        if(d>=10) jobs[d].push_back({d,D,orbit});
    for(d=10;d<N;++d){
        I unresolved=0,labeled=0,hist_only=0,pair_only=0;
        array<int,30> by_k{};
        vector<U> examples;
        for(auto job:jobs[d]){
            D=job.D;
            Hist h=exact_hist(D,d);
            U risky=0;
            for(int k=2;k<=N;++k) if(h[k]){
                I ub=0;
                for(int s=k;s<=N;++s) ub+=min(k*h[s],N*h[s]/s);
                if(ub>(I(1)<<d)) risky|=1u<<k;
            }
            if(!risky){++hist_only;continue;}
            risky&=~(1u<<2);
            if(!risky){++pair_only;continue;}
            ++unresolved;labeled+=job.orbit;
            if(examples.size()<3) examples.push_back(D);
            for(int k=3;k<=N;++k) if(risky>>k&1u) ++by_k[k];
            out<<d<<' '<<D<<' '<<job.orbit<<' '<<risky;
            for(int s=1;s<=N;++s) out<<' '<<h[s];
            out<<'\n';
        }
        out.flush();
        assert(out.good());
        cout<<"d "<<d<<" input "<<jobs[d].size()<<" histogram_pruned "<<hist_only
            <<" perfect_cut_pruned "<<pair_only<<" remaining "<<unresolved
            <<" remaining_labeled "<<labeled<<" risky_anchor_sizes";
        for(int k=3;k<=N;++k) if(by_k[k]) cout<<" "<<k<<":"<<by_k[k];
        cout<<" first_D";
        for(U m:examples) cout<<" "<<m;
        cout<<endl;
    }
}
"""
(work / "hist.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
subprocess.run([compiler, "-O3", "-march=native", "-std=c++17", "hist.cpp", "-o", "hist"],
               cwd=work, check=True, timeout=40)
subprocess.run([str(work / "hist")], cwd=work, check=True, timeout=248)
```
