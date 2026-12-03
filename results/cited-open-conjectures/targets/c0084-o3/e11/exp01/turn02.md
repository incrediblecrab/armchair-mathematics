```python
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def step(v, s):
    u = list(v)
    u[s] = -v[s]
    if s == 1:
        for i in range(len(v)):
            if i != 1:
                u[i] += v[s]
    else:
        u[1] += 2*v[s]
    return tuple(u)

@cache
def lifts(v):
    if v == (1,1,1):
        return {(1,1,1,1): ""}
    out = {}
    for s in range(3):
        if v[s] < 0:
            for h, prefix in lifts(step(v,s)).items():
                for t in ((2,3) if s == 2 else (s,)):
                    assert h[t] > 0
                    out.setdefault(step(h,t), prefix+"abcd"[t])
    return out

jobs = []
for k in range(2,7):
    for base in ("babc"*k+"bab", "bcba"*k+"bcb"):
        v = (1,1,1)
        for g in base:
            s = "abc".index(g)
            assert v[s] > 0
            v = step(v,s)
        mixed = sorted(w for w in lifts(v).values() if "c" in w and "d" in w)
        jobs.append((base,mixed))
assert sum(len(m) for _,m in jobs) == 352

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using ll = long long;
using V = array<ll,4>;
const V E{1,1,1,1};
struct Hash {
    size_t operator()(const V& v) const {
        uint64_t h=1469598103934665603ULL;
        for(ll x:v) h=(h^uint64_t(x))*1099511628211ULL;
        return h^(h>>32);
    }
};
V step(V v,int s) {
    ll h=v[s]; v[s]=-h;
    if(s==1) {v[0]+=h;v[2]+=h;v[3]+=h;}
    else v[1]+=2*h;
    return v;
}
struct Node {
    V v,fold;
    int p,s,l;
    array<int,4> r{-1,-1,-1,-1};
};
using Targets=unordered_map<V,int,Hash>;
struct Stats {
    ll tops=0,pairs=0,positive=0,quiet=0;
    int largest=0;
    array<ll,32> rise{}, projected{};
    void show() const {
        cout<<" mixed="<<tops<<" pairs="<<pairs<<" maxInterval="<<largest
            <<" positive="<<positive<<" zeroWithoutPositivityAbove="<<quiet
            <<" zeroBelowPositivityByMinRise=";
        for(int i=1;i<31;i++) if(rise[i]) cout<<i<<":"<<rise[i]<<",";
        cout<<" lengthPreservingNearBaseLifts=(positive:"<<projected[0]
            <<",noPositiveAbove:"<<projected[31];
        for(int i=1;i<31;i++) if(projected[i]) cout<<",rise"<<i<<":"<<projected[i];
        cout<<")"<<endl;
    }
};
void analyze(const string& w, bool source, Targets& targets, Stats& st) {
    int L=w.size();
    vector<Node> a;
    a.push_back({E,E,-1,-1,0});
    unordered_map<V,int,Hash> id;
    id.emplace(E,0);
    for(char g:w) {
        int s=g-'a', old=a.size();
        for(int p=0;p<old;p++) {
            if(a[p].r[s]>=0 || a[p].v[s]<0) continue;
            assert(a[p].v[s]>0);
            V v=step(a[p].v,s);
            auto it=id.emplace(v,int(a.size())).first;
            int y=it->second;
            if(y==int(a.size())) {
                V f=step(a[p].fold,min(s,2));
                a.push_back({v,f,p,s,a[p].l+1});
            }
            assert(a[y].l==a[p].l+1);
            a[p].r[s]=y; a[y].r[s]=p;
        }
    }
    const int n=a.size();
    int top=0;
    for(char g:w) {top=a[top].r[g-'a'];assert(top>=0);}
    assert(a[top].l==L);
    vector<size_t> off(n+1);
    vector<int> deg(n), mark(n,-1);
    vector<vector<int>> layer(L+1);
    for(int y=0;y<n;y++) {
        off[y+1]=off[y]+a[y].l;
        deg[y]=a[y].l;
        layer[a[y].l].push_back(y);
    }
    assert(layer[L].size()==1);
    vector<int> down(off.back());
    // If y=p*s, deletions are p and u*s for each deletion endpoint u of p.
    // Keep u*s even if the resulting deletion word is not reduced.
    for(int y=1;y<n;y++) {
        int p=a[y].p, s=a[y].s;
        size_t j=off[y];
        down[j++]=p;
        for(size_t h=off[p];h<off[p+1];h++) down[j++]=a[down[h]].r[s];
        assert(j==off[y+1]);
        for(j=off[y];j<off[y+1];j++) {
            int x=down[j];
            assert(x>=0 && a[x].l<a[y].l && mark[x]!=y);
            mark[x]=y; ++deg[x];
        }
    }
    assert(deg[top]==L);
    vector<int> witness(n,-1), best(n,100);
    for(int y=0;y<n;y++) {
        assert(deg[y]>=L);
        if(deg[y]>L) witness[y]=y;
    }
    // Compute the downward closure of positivity using covers only.
    for(int l=L;l>0;l--) for(int y:layer[l]) if(witness[y]>=0)
        for(size_t h=off[y];h<off[y+1];h++) {
            int x=down[h];
            if(a[x].l+1==l && witness[x]<0) witness[x]=witness[y];
        }
    // Independently scan every edge incident from below to a positive vertex.
    for(int y=0;y<n;y++) if(deg[y]>L)
        for(size_t h=off[y];h<off[y+1];h++) {
            int x=down[h]; best[x]=min(best[x],a[y].l-a[x].l);
        }
    auto word=[&](int x){
        string v;
        for(;x;x=a[x].p) v.push_back("abcd"[a[x].s]);
        reverse(v.begin(),v.end()); return v.empty()?string("e"):v;
    };
    ++st.tops; st.pairs+=n; st.largest=max(st.largest,n);
    for(int x=0;x<n;x++) {
        int outcome;
        if(deg[x]>L) {++st.positive; outcome=0;}
        else if(witness[x]<0) {
            assert(best[x]==100);
            ++st.quiet; outcome=31;
        } else {
            if(best[x]==100) {
                int z=witness[x];
                cout<<"COUNTEREXAMPLE J=empty w="<<w<<" length="<<L
                    <<" x="<<word(x)<<" d(x)="<<deg[x]
                    <<" z="<<word(z)<<" d(z)="<<deg[z]<<" interval="<<n<<endl;
                cout<<"All upward neighbors (word,degree):";
                int cnt=0;
                for(int y=0;y<n;y++) for(size_t h=off[y];h<off[y+1];h++)
                    if(down[h]==x) {cout<<" "<<word(y)<<":"<<deg[y];++cnt;}
                cout<<endl; assert(cnt==L-a[x].l); exit(0);
            }
            outcome=best[x]; ++st.rise[outcome];
            if(source && outcome>1) targets.emplace(a[x].v,a[x].l);
        }
        if(!source) {
            auto it=targets.find(a[x].fold);
            if(it!=targets.end() && it->second==a[x].l) ++st.projected[outcome];
        }
    }
}
int main() {
    string base,w; int count; Stats total;
    while(cin>>base>>count) {
        Targets targets; Stats original,batch;
        analyze(base,true,targets,original);
        assert(targets.size()==original.rise[3]);
        for(int i=0;i<count;i++) {
            cin>>w;
            analyze(w,false,targets,batch);
        }
        cout<<"base="<<base<<" sourceNearBases="<<targets.size();
        batch.show();
        total.tops+=batch.tops; total.pairs+=batch.pairs;
        total.positive+=batch.positive; total.quiet+=batch.quiet;
        total.largest=max(total.largest,batch.largest);
        for(int i=0;i<32;i++) {
            total.rise[i]+=batch.rise[i]; total.projected[i]+=batch.projected[i];
        }
    }
    cout<<"TOTAL";total.show();
    ll classified=total.positive+total.quiet;
    for(ll n:total.rise) classified+=n;
    assert(total.tops==352 && classified==total.pairs);
}
'''
data = "".join(f"{base} {len(words)}\n" + "\n".join(words) + "\n"
               for base,words in jobs)
with TemporaryDirectory() as td:
    src, exe = Path(td)/"test.cpp", Path(td)/"test"
    src.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=data,text=True,check=True)
```
