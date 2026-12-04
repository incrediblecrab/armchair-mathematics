```python
from pathlib import Path
import subprocess, time, shutil

work = Path("nt14_split_search")
work.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using M = uint32_t;
using H = uint64_t;
const int CAP = 28;
int low(M x) { return __builtin_ctz(x); }
int sizeM(M x) { return __builtin_popcount(x); }
M bit(int i) { return M(1)<<i; }
struct Graph {
    int n = 0;
    array<M,CAP> A{};
    void edge(int a,int b) { A[a]|=bit(b); A[b]|=bit(a); }
    void cut(int a,int b) { A[a]^=bit(b); A[b]^=bit(a); }
};
Graph read6(const string &s) {
    Graph g; g.n=s[0]-63; int t=0;
    for(int j=1;j<g.n;j++) for(int i=0;i<j;i++,t++)
        if((s[1+t/6]-63) & (32>>(t%6))) g.edge(i,j);
    return g;
}
string write6(const Graph &g,const int *order) {
    int t=0; string s(1+(g.n*(g.n-1)/2+5)/6,0);
    for(int j=1;j<g.n;j++) for(int i=0;i<j;i++,t++)
        if(g.A[order[i]] & bit(order[j])) s[1+t/6] |= 32>>(t%6);
    s[0]=g.n;
    for(char &c:s) c+=63;
    return s;
}
H mixH(H a) {
    a^=a>>30; a*=UINT64_C(0xbf58476d1ce4e5b9);
    a^=a>>27; a*=UINT64_C(0x94d049bb133111eb);
    return a^(a>>31);
}
// A directed root triangle determines the traversal, even under reflection.
string rooted(const Graph &g,int a,int b,int c) {
    int q[CAP], first[CAP], second[CAP], end=1;
    M known=bit(a); q[0]=a; first[a]=b; second[a]=c;
    for(int pos=0;pos<end;pos++) {
        int x=q[pos], t=first[x];
        int p=low((g.A[x]&g.A[t])^bit(second[x]));
        do {
            if(!(known&bit(t))) {
                known|=bit(t); q[end++]=t; first[t]=x; second[t]=p;
            }
            int z=low((g.A[x]&g.A[t])^bit(p)); p=t; t=z;
        } while(t!=first[x]);
    }
    assert(end==g.n);
    return write6(g,q);
}
string canon(const Graph &g) {
    H sig[CAP], tmp[CAP];
    for(int i=0;i<g.n;i++) sig[i]=mixH(sizeM(g.A[i])+1);
    for(int step=0;step<2;step++) {
        for(int i=0;i<g.n;i++) {
            H a=0;
            for(M m=g.A[i];m;m&=m-1) a+=sig[low(m)];
            tmp[i]=mixH(3*sig[i]+a);
        }
        copy(tmp,tmp+g.n,sig);
    }
    H mina=*min_element(sig,sig+g.n);
    pair<H,H> best{UINT64_MAX,UINT64_MAX};
    string ans;
    for(int a=0;a<g.n;a++) if(sig[a]==mina) {
        for(M m=g.A[a];m;m&=m-1) {
            int b=low(m);
            if(sig[b]>best.first) continue;
            for(M h=g.A[a]&g.A[b];h;h&=h-1) {
                int c=low(h); pair<H,H> key{sig[b],sig[c]};
                if(key>best) continue;
                if(key<best) { best=key; ans.clear(); }
                string s=rooted(g,a,b,c);
                if(ans.empty()||s<ans) ans=std::move(s);
            }
        }
    }
    return ans;
}
vector<int> ring_of(const Graph &g,int v) {
    vector<int> ring;
    int a=low(g.A[v]), b=low(g.A[v]&g.A[a]);
    int t=a, p=low((g.A[v]&g.A[a])^bit(b));
    do {
        ring.push_back(t);
        int z=low((g.A[v]&g.A[t])^bit(p)); p=t; t=z;
    } while(t!=a);
    assert(int(ring.size())==sizeM(g.A[v]));
    return ring;
}
int main(int argc,char **argv) {
    int target=stoi(argv[1]);
    Graph oct; oct.n=6;
    for(int i=0;i<6;i++) for(int j=0;j<i;j++) if(i/2!=j/2) oct.edge(i,j);
    vector<string> parents{canon(oct)};
    for(int n=6;n<=target;n++) {
        ofstream out("p"+to_string(n)+".g6",ios::binary);
        for(auto &s:parents) out<<s<<'\n';
        out.close();
        cout<<n<<" "<<parents.size()<<endl;
        if(n==target) break;
        unordered_set<string> children;
        for(auto &s:parents) {
            Graph g=read6(s);
            for(int v=0;v<n;v++) {
                auto r=ring_of(g,v);
                int k=r.size();
                for(int i=0;i<k;i++) for(int j=i+2;j<k;j++) {
                    if(i==0 && j==k-1) continue;
                    Graph ch=g; ch.n=n+1;
                    ch.edge(v,n); ch.edge(n,r[i]); ch.edge(n,r[j]);
                    for(int t=i+1;t<j;t++) { ch.cut(v,r[t]); ch.edge(n,r[t]); }
                    children.emplace(canon(ch));
                }
            }
        }
        parents.assign(children.begin(),children.end());
        sort(parents.begin(),parents.end());
    }
}
'''
(work/"gen.cpp").write_text(src)
t = time.monotonic()
subprocess.run(["g++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=work,check=True)
run = subprocess.run(["./gen","16"],cwd=work,text=True,capture_output=True,timeout=240)
print(run.stdout, run.stderr, "exit", run.returncode, "seconds", round(time.monotonic()-t,2))
if run.returncode == 0:
    import hashlib, networkx as nx
    lines=(work/"p16.g6").read_bytes().splitlines()
    print("order 16 list SHA-256",hashlib.sha256((work/"p16.g6").read_bytes()).hexdigest())
    for s in lines[::max(1,len(lines)//100)]:
        g=nx.from_graph6_bytes(s)
        assert nx.check_planarity(g)[0] and nx.node_connectivity(g)>=4 and len(g.edges)==42
    print("first, last", lines[0],lines[-1], "cwd artifact",work)
```
