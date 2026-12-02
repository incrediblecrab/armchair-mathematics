```python
from pathlib import Path
import json, subprocess, time
from collections import Counter

w = Path("/home/runner/work/_temp/w/cographic7-3_1km6p6")
P = json.loads((w/"parents.json").read_text())
assert len(P) == 365
(w/"cubic.txt").write_text("".join(" ".join(f"{u} {v}" for u,v in E)+"\n" for E in P))

# Every bridgeless target expands to a bridgeless cubic parent. At a vertex
# of degree >=4, separate the two incidences of one cycle through that
# vertex, putting two incidences on one side and all the others on the other
# side. Join the new vertices. The new edge is on the chosen cycle, and
# every old cycle still lifts. This works also when the chosen cycle is a
# loop. Reverse these splits by contracting nonloops; never discard loops.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
struct Graph {
    int n;
    unsigned char a[12][12]{};
    void add(int i,int j,int k=1) {
        a[i][j]+=k;
        if(i!=j) a[j][i]+=k;
    }
    Graph contract(int i,int j) const {
        assert(i<j && a[i][j]);
        Graph h{n-1};
        int f[12];
        for(int k=0;k<n;k++) f[k]=(k==j?i:k-(k>j));
        for(int u=0;u<n;u++) for(int v=u;v<n;v++)
            h.add(f[u],f[v],int(a[u][v])-(u==i&&v==j));
        return h;
    }
};
Graph unpack(int n,const string& s) {
    Graph g{n};
    int p=0;
    for(int i=0;i<n;i++) for(int j=i;j<n;j++) g.add(i,j,s[p++]);
    return g;
}
struct Partition {int ord[12]{}, end[12]{}, nc=0;};
using Sig = array<unsigned char,13>;
string canon(const Graph& g,Partition p) {
    const int n=g.n;
    while(true) {
        Sig sig[12]{};
        for(int v=0;v<n;v++) {
            sig[v][0]=g.a[v][v];
            for(int t=0,k=0;t<p.nc;t++) for(;k<p.end[t];k++)
                sig[v][t+1]+=g.a[v][p.ord[k]];
        }
        Partition q=p;
        q.nc=0;
        for(int t=0,lo=0;t<p.nc;t++) {
            int hi=p.end[t];
            sort(q.ord+lo,q.ord+hi,[&](int u,int v){return sig[u]<sig[v];});
            for(int j=lo+1;j<hi;j++) if(sig[q.ord[j-1]]!=sig[q.ord[j]])
                q.end[q.nc++]=j;
            q.end[q.nc++]=hi;
            lo=hi;
        }
        bool stable=q.nc==p.nc;
        p=q;
        if(stable || p.nc==n) break;
    }
    if(p.nc==n) {
        string s;
        s.reserve(n*(n+1)/2);
        for(int i=0;i<n;i++) for(int j=i;j<n;j++)
            s.push_back(g.a[p.ord[i]][p.ord[j]]);
        return s;
    }
    int cell=-1, size=n+1, start=0;
    for(int t=0,lo=0;t<p.nc;t++) {
        int z=p.end[t]-lo;
        if(z>1 && z<size) {size=z; cell=t; start=lo;}
        lo=p.end[t];
    }
    string best;
    for(int j=start;j<p.end[cell];j++) {
        int u=p.ord[j];
        bool skipped=false;
        for(int h=start;h<j&&!skipped;h++) {
            int v=p.ord[h];
            bool twin=g.a[u][u]==g.a[v][v];
            for(int k=0;k<n&&twin;k++) if(k!=u&&k!=v) twin=g.a[u][k]==g.a[v][k];
            skipped=twin;
        }
        if(skipped) continue;
        Partition q=p;
        swap(q.ord[start],q.ord[j]);
        for(int h=q.nc;h>cell;h--) q.end[h]=q.end[h-1];
        q.end[cell]=start+1; q.nc++;
        string s=canon(g,q);
        if(best.empty()||s<best) best=s;
    }
    return best;
}
string key(const Graph& g) {
    Partition p;
    for(int j=0;j<g.n;j++) p.ord[j]=j;
    p.end[0]=g.n; p.nc=1;
    return canon(g,p);
}
int main() {
    ifstream in("cubic.txt");
    unordered_set<string> curr;
    int u,v;
    while(in>>u>>v) {
        Graph g{12};
        g.add(u,v);
        for(int j=1;j<18;j++) {in>>u>>v; assert(in); g.add(u,v);}
        curr.insert(key(g));
    }
    assert(curr.size()==365);
    for(int n=12;n>=1;n--) {
        vector<string> keys(curr.begin(),curr.end());
        sort(keys.begin(),keys.end());
        ofstream out("cores"+to_string(n)+".bin",ios::binary);
        unordered_set<string> next;
        int looped=0, simple=0;
        unsigned long long trials=0;
        for(auto& s:keys) {
            out.write(s.data(),s.size());
            Graph g=unpack(n,s);
            bool L=false, S=true;
            int m=0;
            for(int i=0;i<n;i++) {
                int degree=g.a[i][i];
                for(int j=0;j<n;j++) degree+=g.a[i][j];
                assert(degree>=3);
                if(g.a[i][i]) L=true;
                for(int j=i;j<n;j++) {
                    m+=g.a[i][j];
                    if(g.a[i][j]>1) S=false;
                    if(j!=i && g.a[i][j]) {
                        next.insert(key(g.contract(i,j)));
                        trials++;
                    }
                }
            }
            assert(m==n+6 && key(g)==s);
            looped+=L; simple+=S&&!L;
        }
        out.close(); assert(out);
        cout<<n<<" vertices: "<<keys.size()<<" classes, "<<looped
            <<" with loops, "<<simple<<" simple; "<<trials<<" contractions"<<endl;
        curr.swap(next);
    }
}
'''
(w/"cores.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","cores.cpp","-o","cores"],cwd=w,check=True)
t=time.monotonic()
subprocess.run([str(w/"cores")],cwd=w,check=True)
print("generation seconds",round(time.monotonic()-t,2),flush=True)
exec((w/"common.py").read_text())
for n in (1,4,8):
    z=n*(n+1)//2
    data=(w/f"cores{n}.bin").read_bytes()
    s=data[:z]
    E=[(i,j) for (i,j),q in zip(((i,j) for i in range(n) for j in range(i,n)),s) for _ in range(q)]
    f,h,g=direct_KH(E)
    print("sample",n,"edges",E,"cyclic sets",f,"Gamma",g,"disc",disc(g),flush=True)
```
