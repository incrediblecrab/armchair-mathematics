```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ht27native_", dir=".")).resolve()
print("Private census directory:", work.name, flush=True)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No native compiler; use the Python generator in subsequent batches"

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using B=unsigned char;
using Mask=unsigned;
struct T {
    B n=4, f[16][16]{}, r[16][16]{}, deg[16]{};
    Mask adj[16]{};
    void face(int a,int b,int c) {
        f[a][b]=c; f[b][c]=a; f[c][a]=b;
        r[a][c]=b; r[b][a]=c; r[c][b]=a;
    }
    void edge(int a,int b) {
        adj[a]|=1u<<b; adj[b]|=1u<<a;
        ++deg[a]; ++deg[b];
    }
    void unedge(int a,int b) {
        adj[a]^=1u<<b; adj[b]^=1u<<a;
        --deg[a]; --deg[b];
    }
    int tag(int v) const {
        int s=0,q=0;
        for(Mask m=adj[v];m;m&=m-1) {
            int k=deg[__builtin_ctz(m)]; s+=k; q+=k*k;
        }
        return (deg[v]*256+s)*4096+q;
    }
    string key(int rootTag,const int *tags) const {
        int second=1<<30;
        for(int v=0;v<n;++v) if(tags[v]==rootTag)
            for(Mask m=adj[v];m;m&=m-1)
                second=min(second,tags[__builtin_ctz(m)]);
        array<B,128> best{},code{};
        int len=n+6*n-12;
        best.fill(255);
        for(int v=0;v<n;++v) if(tags[v]==rootTag) {
            for(Mask m=adj[v];m;m&=m-1) {
                int w=__builtin_ctz(m);
                if(tags[w]!=second) continue;
                for(int s=0;s<2;++s) {
                    const auto &next=s?r:f;
                    B label[16],order[16],base[16];
                    memset(label,255,16); label[v]=0; order[0]=v; base[v]=w;
                    int count=1,h=0,cmp=0;
                    for(int i=0;i<count && cmp<=0;++i) {
                        int a=order[i],b=base[a];
                        code[h]=deg[a]; if(!cmp) cmp=int(code[h])-int(best[h]); ++h;
                        for(int j=0;j<deg[a] && cmp<=0;++j) {
                            if(label[b]==255) {
                                order[count]=b; label[b]=count++; base[b]=a;
                            }
                            code[h]=label[b]; if(!cmp) cmp=int(code[h])-int(best[h]); ++h;
                            b=next[a][b];
                        }
                    }
                    if(cmp<0) memcpy(best.data(),code.data(),len);
                }
            }
        }
        return string(reinterpret_cast<const char*>(best.data()),len);
    }
    string packed() const {
        string p;
        for(int a=0;a<n;++a)
            for(Mask m=adj[a];m;m&=m-1) {
                int b=__builtin_ctz(m),c=f[a][b];
                if(a<b && a<c) {p.push_back(a); p.push_back(b); p.push_back(c);}
            }
        if(int(p.size())!=3*(2*n-4)) abort();
        return p;
    }
    static T unpack(const string &p,int n) {
        T t; t.n=n;
        for(size_t j=0;j<p.size();j+=3) {
            int a=p[j],b=p[j+1],c=p[j+2];
            t.face(a,b,c);
            for(auto xy:{pair<int,int>{a,b},{b,c},{c,a}})
                if(!(t.adj[xy.first]&(1u<<xy.second))) t.edge(xy.first,xy.second);
        }
        return t;
    }
};

int main(int argc,char**argv) {
    if(argc!=2) return 2;
    string dir=argv[1];
    vector<string> cur{string("\0\1\2\0\3\1\0\2\3\1\3\2",12)};
    int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722,2406841};
    auto start=chrono::steady_clock::now();
    for(int n=4;n<=15;++n) {
        int limit=31-2*n;
        ofstream file(dir+"/dual"+to_string(n)+".bin",ios::binary);
        int hist[16]{};
        for(auto &p:cur) {
            T t=T::unpack(p,n);
            int k=count(t.deg,t.deg+n,3);
            ++hist[k];
            if(k<=limit) file.write(p.data(),p.size());
        }
        file.close();
        if(!file) return 4;
        cout<<"dual order "<<n<<", triangulations "<<cur.size()
            <<", histogram(degree-three vertices)";
        for(int j=0;j<=n;++j) if(hist[j]) cout<<" "<<j<<":"<<hist[j];
        cout<<", seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(n<15 && int(cur.size())!=known[n]) return 3;
        if(n==15) break;
        unordered_set<string> seen;
        vector<string> out;
        for(const string &p:cur) {
            T t=T::unpack(p,n);
            for(int v=0;v<n;++v) {
                int k=t.deg[v]; B ring[32];
                ring[0]=__builtin_ctz(t.adj[v]);
                for(int j=1;j<k+3;++j) ring[j]=t.f[v][ring[j-1]];
                for(int len=1;len<=3 && 2*len<=k;++len) {
                    int mind=len+2;
                    // If the new minimum-degree vertex has degree >3,
                    // only the two ends of the interval gain a degree.
                    int small=0;
                    for(int j=0;j<n;++j) if(j!=v && t.deg[j]<mind) ++small;
                    if(small>2) continue;
                    for(int i=0;i<k;++i) {
                        int a=ring[i],b=ring[i+len];
                        if(small!=(t.deg[a]<mind)+(t.deg[b]<mind) ||
                           t.deg[a]+1<mind || t.deg[b]+1<mind) continue;
                        T h=t; ++h.n;
                        for(int j=i+1;j<i+len;++j) h.unedge(v,ring[j]);
                        h.edge(v,n);
                        for(int j=i;j<=i+len;++j) h.edge(n,ring[j]);
                        for(int j=i;j<i+len;++j) h.face(n,ring[j],ring[j+1]);
                        h.face(v,a,n); h.face(v,n,b);
                        if(n==14 && count(h.deg,h.deg+h.n,3)>1) continue;
                        int root=h.tag(n),tags[16]; tags[n]=root;
                        bool first=true;
                        for(int j=0;j<n;++j) {
                            tags[j]=h.tag(j);
                            if(tags[j]<root) {first=false;break;}
                        }
                        if(!first) continue;
                        if(seen.emplace(h.key(root,tags)).second) out.push_back(h.packed());
                    }
                }
            }
        }
        cur.swap(out);
    }
}
'''
(work/"dual.cc").write_text(src)
exe = str(work/"dual")
subprocess.run([cc,"-std=c++17","-O3","-o",exe,str(work/"dual.cc")],check=True)
try:
    p = subprocess.run([exe,str(work)],timeout=269,check=True)
except subprocess.TimeoutExpired:
    print("Generator timed out; completed levels remain available.",flush=True)
print("Stored kernel counts (triangle-count filter only):",
      {p.stem:p.stat().st_size//(3*(2*int(p.stem[4:])-4))
       for p in sorted(work.glob("dual*.bin"))},flush=True)
```
