```python
from math import comb
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import base64, zlib, subprocess, shutil

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <string>
#include <vector>
using namespace std;
using Z = long long;
using Bits = vector<unsigned long long>;
Z C[63][63];

struct Profile { array<int,5> a{}; int rank=0; Z w=1; };

vector<Profile> profiles(const vector<int>& cuts,int l,int f,int k,int j) {
    vector<Profile> out;
    Profile p;
    auto visit = [&](auto&& self,int t,int left,int right,int rank,Z w)->void {
        if(right>j) return;
        if(t+1==(int)cuts.size()) {
            if(left>=k) { p.rank=rank; p.w=w; out.push_back(p); }
            return;
        }
        int d=cuts[t+1]-cuts[t];
        for(int x=0;x<=d;++x) {
            p.a[t]=x;
            self(self,t+1,left+(cuts[t+1]<=l ? x:0),
                 right+(cuts[t]>=l+f ? x:0),rank+x,w*C[d][x]);
        }
    };
    visit(visit,0,0,0,0,1);
    return out;
}

struct Groups {
    map<Bits,int> ids;
    vector<Bits> keys;
    vector<Z> weight;
    vector<int> id;
    void append(Bits b,Z w) {
        auto [it,fresh]=ids.emplace(b,(int)weight.size());
        if(fresh) { keys.push_back(move(b)); weight.push_back(0); }
        id.push_back(it->second); weight[it->second]+=w;
    }
};
bool bit(const Bits& b,int i) { return (b[i/64]>>(i%64))&1ULL; }

struct Dinic {
    struct Edge { int v,rev; Z cap; };
    vector<vector<Edge>> g;
    vector<int> level,ptr;
    Dinic(int n):g(n),level(n),ptr(n) {}
    void edge(int u,int v,Z c) {
        int a=g[u].size(),b=g[v].size();
        g[u].push_back({v,b,c}); g[v].push_back({u,a,0});
    }
    bool bfs(int s,int t) {
        fill(level.begin(),level.end(),-1);
        queue<int> q; q.push(s); level[s]=0;
        while(!q.empty()) {
            int u=q.front(); q.pop();
            for(auto& e:g[u]) if(e.cap && level[e.v]<0) {
                level[e.v]=level[u]+1; q.push(e.v);
            }
        }
        return level[t]>=0;
    }
    Z send(int u,int t,Z lim) {
        if(u==t) return lim;
        for(int& i=ptr[u];i<(int)g[u].size();++i) {
            auto& e=g[u][i];
            if(!e.cap || level[e.v]!=level[u]+1) continue;
            Z w=send(e.v,t,min(lim,e.cap));
            if(w) { e.cap-=w; g[e.v][e.rev].cap+=w; return w; }
        }
        return 0;
    }
    Z run(int s,int t,Z inf) {
        Z flow=0;
        while(bfs(s,t)) {
            fill(ptr.begin(),ptr.end(),0);
            while(Z x=send(s,t,inf)) flow+=x;
        }
        return flow;
    }
};

void solve(int n,int i,int h,Z benchmark) {
    int m=n-1,s=(n-24)/2,f=m-23-2*s,l=12+2*i,r=11+2*h;
    vector<int> cuts={0,l,l+f,r,r+f,m};
    sort(cuts.begin(),cuts.end());
    cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
    int D=cuts.size()-1;
    array<int,5> d{};
    for(int t=0;t<D;++t) d[t]=cuts[t+1]-cuts[t];
    auto A=profiles(cuts,l,f,12+i,s-i), B=profiles(cuts,r,f,11+h,s-h);
    Groups L,R;
    for(const auto& a:A) {
        Bits mask((B.size()+63)/64);
        for(int v=0;v<(int)B.size();++v) {
            const auto& b=B[v]; int I=0;
            for(int t=0;t<D;++t) I+=max(0,a.a[t]+b.a[t]-d[t]);
            if(I<12 || m-a.rank-b.rank+I<12) mask[v/64]|=1ULL<<(v%64);
        }
        L.append(move(mask),a.w);
    }
    int na=L.weight.size();
    for(int v=0;v<(int)B.size();++v) {
        Bits mask((na+63)/64);
        for(int u=0;u<na;++u)
            if(bit(L.keys[u],v)) mask[u/64]|=1ULL<<(u%64);
        R.append(move(mask),B[v].w);
    }
    int nb=R.weight.size(),S=na+nb,T=S+1;
    Z total=accumulate(L.weight.begin(),L.weight.end(),0LL)
           +accumulate(R.weight.begin(),R.weight.end(),0LL), inf=total+1;
    Dinic net(T+1);
    for(int u=0;u<na;++u) net.edge(S,u,L.weight[u]);
    for(int v=0;v<nb;++v) net.edge(na+v,T,R.weight[v]);
    for(int v=0;v<nb;++v) for(int u=0;u<na;++u)
        if(bit(R.keys[v],u)) net.edge(u,na+v,inf);
    Z flow=net.run(S,T,inf);

    // Check an upper certificate: a nonnegative packing on conflict edges.
    vector<Z> usedB(nb);
    Z packed=0;
    for(int u=0;u<na;++u) {
        Z used=0;
        for(const auto& e:net.g[u]) if(na<=e.v && e.v<S) {
            Z w=net.g[e.v][e.rev].cap;
            assert(w>=0 && (!w || bit(R.keys[e.v-na],u)));
            used+=w; usedB[e.v-na]+=w;
        }
        assert(used<=L.weight[u]); packed+=used;
    }
    assert(packed==flow);
    for(int v=0;v<nb;++v) assert(usedB[v]<=R.weight[v]);

    // Check the matching lower certificate on the original, unmerged profiles.
    string ka(A.size(),'0'),kb(B.size(),'0');
    Z kept=0;
    for(int u=0;u<(int)A.size();++u) if(net.level[L.id[u]]>=0)
        { ka[u]='1'; kept+=A[u].w; }
    for(int v=0;v<(int)B.size();++v) if(net.level[na+R.id[v]]<0)
        { kb[v]='1'; kept+=B[v].w; }
    assert(kept==total-flow);
    for(int u=0;u<(int)A.size();++u) if(ka[u]=='1')
        for(int v=0;v<(int)B.size();++v) if(kb[v]=='1') {
            int ones=0,zeros=0;
            for(int t=0;t<D;++t) {
                int x=A[u].a[t]+B[v].a[t];
                ones+=max(x-d[t],0); zeros+=max(d[t]-x,0);
            }
            assert(ones>=12 && zeros>=12);
        }
    cout<<n<<" "<<i<<" "<<h<<" "<<total<<" "<<flow<<" "<<kept;
    if(kept>benchmark) cout<<" "<<ka<<" "<<kb;
    cout<<"\n";
}
int main() {
    for(int m=0;m<=62;++m) {
        C[m][0]=C[m][m]=1;
        for(int j=1;j<m;++j) C[m][j]=C[m-1][j-1]+C[m-1][j];
    }
    int n,i,h; Z p;
    while(cin>>n>>i>>h>>p) solve(n,i,h,p);
}
"""

def lowtail(m, k):
    return sum(comb(m, z) for z in range(k + 1))

def katona(m, t):
    e = (m-t) % 2
    return (1 << e) * lowtail(m-e, (m-e-t)//2)

def section(n, b, i):
    s = (n-24)//2
    j = s-i
    l, r = 12-b+2*i, 11+b+2*j
    return (1 << (n-1-l-r)) * lowtail(l, i) * lowtail(r, j)

with TemporaryDirectory() as td:
    exe = str(Path(td)/"sections")
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    for n in (62,61):
        s = (n-24)//2
        P = max(katona(h,12)*katona(n-h,12) for h in range(12,n-11))
        raw = {(i,h):section(n,0,i)+section(n,1,h)
               for i,h in product(range(s+1),repeat=2)}
        # Complement and reverse [n-1], and flip bit n: (i,h) -> (s-h,s-i).
        reps = [(i,h) for (i,h),v in raw.items() if v>=P and i+h<=s]
        inp = "".join(f"{n} {i} {h} {P}\n" for i,h in reps)
        out = subprocess.run([exe], input=inp, text=True, capture_output=True)
        if out.returncode:
            raise RuntimeError((out.returncode,out.stderr))
        exact, witnesses = {}, {}
        for line in out.stdout.splitlines():
            fields = line.split()
            nn,i,h,total,flow,kept = map(int,fields[:6])
            assert nn==n and raw[i,h]==raw[s-h,s-i]==total and total-flow==kept
            for key in [(i,h),(s-h,s-i)]:
                exact[key]=kept
            if kept>P:
                witnesses[i,h]=fields[6:]
        assert set(exact)=={key for key,v in raw.items() if v>=P}
        best=max(exact.values())
        bounds={key:exact.get(key,v) for key,v in raw.items()}
        assert best==max(bounds.values())
        winners=sorted(key for key,v in exact.items() if v==best)
        print("n, product, maximum, gain:",n,P,best,best-P)
        print("pairs, raw-pruned, flow representatives, exact pairs:",
              len(raw),len(raw)-len(exact),len(reps),len(exact))
        print("maximizing cut indices (i0,i1):",winners)
        print("largest upper bound outside winners:",max(v for v in bounds.values() if v<best))
        print("winner certificates (i0,i1,raw,packing):",
              [(i,h,raw[i,h],raw[i,h]-best) for i,h in winners])
        records="".join(f"{i},{h},{raw[i,h]},{bounds[i,h]}\n" for i,h in sorted(raw))
        print("SHA256 of i0,i1,raw,upper LF records:",sha256(records.encode()).hexdigest())
        if best>P:
            key=min(k for k in witnesses if exact[k]==best)
            print("Counterexample cuts:",key)
            for b,mask in enumerate(witnesses[key]):
                print("section",b,"keep bits in lexicographic valid-profile order, zlib/base64:",
                      base64.b64encode(zlib.compress(mask.encode(),9)).decode())
```

