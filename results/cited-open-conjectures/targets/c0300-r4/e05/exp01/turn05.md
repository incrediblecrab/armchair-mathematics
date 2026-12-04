```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

# Two nonadjacent degree-two vertices cannot share a neighbor in a tight
# 24-core: removing their closed neighborhoods leaves >=19 vertices,
# hence an independent 8-set extendible by both. Thus subdivided kernel
# edges form a matching, and none is subdivided more than twice.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U = unsigned;
using L = uint64_t;
using Face = array<int,3>;
using Map = vector<Face>;
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
int lb(L x){return __builtin_ctzll(x);}
struct Rotation {
    int n, cw[15][15]{}, ccw[15][15]{}, face[15][15]{}, deg[15]{};
    U adj[15]{};
    Rotation(const Map& f):n(int(f.size())/2+2){
        for(int i=0;i<(int)f.size();i++) for(int j=0;j<3;j++){
            int u=f[i][j],v=f[i][(j+1)%3],w=f[i][(j+2)%3];
            cw[u][v]=w;ccw[u][w]=v;face[u][v]=i;adj[u]|=1u<<v;deg[u]++;
        }
    }
    string key(){
        int bestroot=-1;
        string best;
        int sig[15]{};
        for(int u=0;u<n;u++){
            int mn=20,mx=0;
            for(U a=adj[u];a;a&=a-1){
                int d=deg[bit(a)];mn=min(mn,d);mx=max(mx,d);
            }
            sig[u]=((15-deg[u])*16+mx)*16+mn;
        }
        for(int u=0;u<n;u++) for(U a=adj[u];a;a&=a-1){
            int v=bit(a),s=sig[u]*4096+sig[v];
            if(s<bestroot) continue;
            if(s>bestroot){bestroot=s;best.clear();}
            for(int rev=0;rev<2;rev++){
                int (*rot)[15]=rev?ccw:cw;
                int id[15]{}, queue[15], start[15],cnt=1;
                id[u]=1;queue[0]=u;start[u]=v;
                string t;t.reserve(100);
                for(int i=0;i<cnt;i++){
                    int x=queue[i],y=start[x];
                    t.push_back(char(deg[x]+16));
                    do{
                        if(!id[y]){
                            queue[cnt++]=y;id[y]=cnt;start[y]=x;
                        }
                        t.push_back(char(id[y]));
                        y=rot[x][y];
                    }while(y!=start[x]);
                }
                if(best.empty() || t<best) best=move(t);
            }
        }
        return best;
    }
};
vector<Map> grow(const vector<Map>& in){
    unordered_set<string> seen;
    vector<Map> out;
    for(const auto& f:in){
        Rotation r(f);
        int n=r.n;
        for(int u=0;u<n;u++) for(U a=r.adj[u];a;a&=a-1){
            int v[4]={bit(a)};
            U removed=0;
            for(int q=1;q<=3 && q<r.deg[u];q++){
                v[q]=r.cw[u][v[q-1]];
                removed|=1u<<r.face[u][v[q-1]];
                if(q==1 && (u>v[0] || u>v[1])) continue;
                if(q==2 && u>v[1]) continue;
                // Reverse a contraction at a minimum-degree vertex.
                bool ok=true;
                for(int x=0;x<n;x++){
                    int d=r.deg[x]+(x==v[0])+(x==v[q])+(x==u)*(2-q);
                    if(d<q+2){ok=false;break;}
                }
                if(!ok) continue;
                Map g;
                for(int i=0;i<(int)f.size();i++) if(!(removed>>i&1))g.push_back(f[i]);
                g.push_back({n,u,v[0]});
                for(int j=0;j<q;j++)g.push_back({n,v[j],v[j+1]});
                g.push_back({n,v[q],u});
                if(seen.insert(Rotation(g).key()).second)out.push_back(move(g));
            }
        }
    }
    return out;
}
bool has(const U *a,U m,int k){
    if(k<=0)return true;
    if(pc(m)<k)return false;
    int pivot=-1,dmin=32;
    for(U t=m;t;t&=t-1){
        int u=bit(t),d=pc(a[u]&m);
        if(d<dmin){pivot=u;dmin=d;if(d<=1)break;}
    }
    U rest=m^(1u<<pivot);
    if(has(a,rest&~a[pivot],k-1))return true;
    return dmin>1 && has(a,rest,k);
}
struct Expand {
    int n,e=0;
    U a[24]{},em[40]{};
    int u[40],v[40];
    L compatible[40]{};
    vector<L> tri;
    long long &leaves,&tight;
    Expand(const Map& f,long long &l,long long &h):n(f.size()),leaves(l),tight(h){
        Rotation r(f);
        for(int i=0;i<n;i++)for(int j=0;j<3;j++){
            int z=r.face[f[i][(j+1)%3]][f[i][j]];
            if(i<z){u[e]=i;v[e]=z;em[e++]=(1u<<i)|(1u<<z);a[i]|=1u<<z;a[z]|=1u<<i;}
        }
        for(int i=0;i<e;i++){
            for(int j=0;j<e;j++)if(!(em[i]&em[j]))compatible[i]|=L(1)<<j;
            for(U t=a[u[i]]&a[v[i]];t;t&=t-1){
                int w=bit(t);if(w<=v[i])continue;
                U tm=em[i]|(1u<<w);L tr=0;
                for(int j=0;j<e;j++)if((tm&em[j])==em[j])tr|=L(1)<<j;
                tri.push_back(tr);
            }
        }
    }
    void test(L one,L two){
        leaves++;
        U b[24];copy(a,a+24,b);
        int next=n;
        for(L t=one|two;t;t&=t-1){
            int j=lb(t),x=u[j],y=v[j],z=next++;
            b[x]^=1u<<y;b[y]^=1u<<x;
            b[x]|=1u<<z;b[z]=1u<<x;
            if(two>>j&1){b[z]|=1u<<next;b[next]=1u<<z;z=next++;}
            b[y]|=1u<<z;b[z]|=1u<<y;
        }
        if(next!=24)abort();
        if(has(b,(1u<<24)-1,10))return;
        if(!has(b,(1u<<24)-1,9))abort();
        tight++;
        string s="W";int val=0,ct=0;
        for(int j=1;j<24;j++)for(int i=0;i<j;i++){
            val=2*val+((b[j]>>i)&1);
            if(++ct==6){s+=char(63+val);val=ct=0;}
        }
        if(ct)s+=char(63+(val<<(6-ct)));
        printf("G %s\n",s.c_str());
    }
    void rec(L avail,L one,L two,int left){
        L todo=0;int best=4;
        for(L tr:tri)if(!(tr&(one|two))){
            L opts=avail&tr;int sz=__builtin_popcountll(opts);
            if(!sz)return;
            if(sz<best){best=sz;todo=opts;}
        }
        if(!left){if(!todo)test(one,two);return;}
        if(!avail || 2*__builtin_popcountll(avail)<left)return;
        bool forced=todo!=0;
        if(!forced)todo=avail;
        while(todo){
            int j=lb(todo);L b=L(1)<<j;todo^=b;
            if(!forced)avail^=b;
            L na=avail&compatible[j];
            rec(na,one|b,two,left-1);
            if(left>=2)rec(na,one,two|b,left-2);
        }
    }
    void run(){
        if(24-n<=n && !has(a,(1u<<n)-1,10))rec((L(1)<<e)-1,0,0,24-n);
    }
};
int main(){
    vector<Map> level={{{0,1,2},{0,3,1},{0,2,3},{1,3,2}}};
    int counts[]={1,1,2,5,14,50,233,1249,7595,49566};
    for(int m=4;m<=13;m++){
        if((int)level.size()!=counts[m-4]){printf("BAD %d %zu\n",m,level.size());return 2;}
        long long leaves=0,hits=0;
        for(auto& f:level)Expand(f,leaves,hits).run();
        printf("LEVEL %d kernels %zu expansions %lld tight_labeled %lld\n",m,level.size(),leaves,hits);
        fflush(stdout);
        if(m<13)level=grow(level);
    }
}
"""
known = [
    "Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G?GC??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?GA?C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G??C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G?_C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????H??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??H??C??H??@G???_?@@",
    "Whe?OKCGG?a@?Q?`GC??E?????G?@G??C??H??@G???_?@@",
]
graphs = [nx.from_graph6_bytes(s.encode()) for s in known]
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"cores.cpp").write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", str(p/"cores.cpp"), "-o", str(p/"cores")],
                       check=True)
        with subprocess.Popen([str(p/"cores")], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                if not line.startswith("G "):
                    print(line.rstrip(), flush=True)
                    continue
                s = line.split()[1]
                G = nx.from_graph6_bytes(s.encode())
                if not any(nx.is_isomorphic(G, H) for H in graphs):
                    assert nx.is_connected(G) and nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
                    graphs.append(G)
                    print("NEW", len(graphs), s, "ports", [v for v in G if G.degree(v)==2], flush=True)
            assert proc.wait()==0
else:
    print("C++ compiler not available")
print("Recovered", len(graphs), "of 16")
```
