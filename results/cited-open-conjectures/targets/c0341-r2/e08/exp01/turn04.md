```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
from collections import defaultdict
import networkx as nx

# Exhaust k=2. A zero-labelled connected component contracts to one vertex.
# Parallel quotient edges must have equal labels: every cut is equal on them.
E = sorted({tuple(sorted(e)) for e in
            [(i,(i+1)%5) for i in range(5)] + [(5,i) for i in range(1,5)] +
            [(6,i) for i in range(5)] + [(7,i) for i in (0,1,4,5)]})
H = nx.Graph(E)
def partitions(a):
    if len(a)==8:
        yield a
    else:
        for j in range(max(a)+2):
            yield from partitions(a+(j,))
groups = defaultdict(list)
for a in partitions((0,)):
    n = max(a)+1
    if not all(nx.is_connected(H.subgraph([i for i in range(8) if a[i]==j])) for j in range(n)):
        continue
    Q = nx.Graph()
    Q.add_nodes_from(range(n))
    Q.add_edges_from((a[u],a[v]) for u,v in E if a[u]!=a[v])
    key = n,tuple(sorted(d for v,d in Q.degree()))
    for rec in groups[key]:
        if nx.is_isomorphic(rec[0],Q):
            rec[1]+=1
            break
    else:
        groups[key].append([Q,1,a])
cases = sorted((rec for group in groups.values() for rec in group),
               key=lambda rec:-len(rec[0]))
print("quotient isomorphism classes",len(cases),"connected partitions",sum(r[1] for r in cases),flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct T { U x=0,y=0; bool ok=false; };
struct Rule { vector<int> e; vector<T> t; };
int n,m,pw[19],base,low,dig[18],col[8],distc[10][10],N;
pair<int,int> ed[18];
vector<pair<int,int>> prevs[8];
vector<Rule> endat[18];
vector<uint32_t> can;
long long adm,irr,miss,missirr;
vector<pair<int,bool>> samples;
void palettes(int v,int code) {
    if(v==n) {can[code/base]|=uint32_t(1)<<(code%base);return;}
    for(int c=0;c<(v?10:1);c++) {
        col[v]=c; int t=code;
        for(auto [u,w]:prevs[v]) t+=distc[col[u]][c]*w;
        palettes(v+1,t);
    }
}
bool valid(const vector<int>& a,int L) {
    for(int x:a) if(x<0 || 2*x>L) return false;
    if(a.size()==1) return true;
    int ev=0,od=1000;
    for(int x:a) {
        int e=min(ev+2*x,od+L-2*x);
        od=min(od+2*x,ev+L-2*x);
        ev=e;
    }
    return od>=L;
}
void rule(vector<int> ids) {
    sort(ids.begin(),ids.end());
    Rule r{ids,vector<T>(pw[ids.size()])};
    for(int z=0;z<(int)r.t.size();z++) {
        vector<int>a; int v=z;
        for(int i:ids){a.push_back(v%3+1);v/=3;}
        T &t=r.t[z]; t.ok=valid(a,7);
        if(!t.ok) continue;
        for(int s=0;s<N;s++){
            vector<int>b=a;
            for(int j=0;j<(int)ids.size();j++){
                auto [u,v]=ed[ids[j]];
                b[j]-=((s>>u)^(s>>v))&1;
            }
            if(valid(b,5)) (s<64?t.x:t.y)|=U(1)<<(s%64);
        }
    }
    endat[ids.back()].push_back(move(r));
}
void dfs(int i,int code,U x,U y) {
    if(i==m){
        ++adm; bool ir=!(x|y); irr+=ir;
        if(!((can[code/base]>>(code%base))&1)){
            ++miss; missirr+=ir;
            if(samples.size()<4) samples.push_back({code,ir});
        }
        return;
    }
    for(int z=0;z<3;z++){
        dig[i]=z; U a=x,b=y; bool ok=true;
        for(const auto &r:endat[i]){
            int ix=0;
            for(auto j=r.e.rbegin();j!=r.e.rend();++j) ix=3*ix+dig[*j];
            const T&t=r.t[ix]; if(!t.ok){ok=false;break;} a&=t.x;b&=t.y;
        }
        if(ok) dfs(i+1,code+z*pw[i],a,b);
    }
}
int main(){
    pw[0]=1;for(int i=1;i<=18;i++)pw[i]=3*pw[i-1];
    vector<int>p;
    for(int z=0;z<32;z++)if(__builtin_popcount((unsigned)z)==2)p.push_back(z);
    for(int i=0;i<10;i++)for(int j=0;j<10;j++)
        distc[i][j]=2-__builtin_popcount((unsigned)(p[i]&p[j]));
    int nc;
    while(cin>>n>>m>>nc){
        for(auto &v:prevs)v.clear();
        for(auto &v:endat)v.clear();
        samples.clear();adm=irr=miss=missirr=0;N=1<<(n-1);
        for(int i=0;i<m;i++){
            int u,v;cin>>u>>v; ed[i]={u,v};
            prevs[max(u,v)].push_back({min(u,v),pw[i]});rule({i});
        }
        for(int i=0;i<nc;i++){
            int l;cin>>l;vector<int>ids(l);
            for(int &j:ids)cin>>j;
            rule(ids);
        }
        low=min(m,3);base=pw[low];
        can.assign(pw[m]/base,0);palettes(0,0);
        // Separable OR transform: distance j accepts positive labels j,j+1.
        for(int h=0;h<low;h++){
            uint32_t mask=0;
            for(int j=0;j<base;j++)if(j/pw[h]%3<2)mask|=uint32_t(1)<<j;
            for(auto &w:can)w|=(w>>pw[h])&mask;
        }
        for(int h=low;h<m;h++){
            int s=pw[h-low];
            for(int i=0;i<(int)can.size();i+=3*s) for(int j=i;j<i+s;j++){
                can[j]|=can[j+s];can[j+s]|=can[j+2*s];
            }
        }
        U x=N>=64?~U(0):(U(1)<<N)-1;
        dfs(0,0,x,N==128?~U(0):0);
        cout<<adm<<" "<<irr<<" "<<miss<<" "<<missirr;
        for(auto [z,ir]:samples)cout<<" "<<z<<":"<<ir;
        cout<<endl;
    }
}
'''
def encode(Q):
    edges=sorted(tuple(sorted(e)) for e in Q.edges())
    circuits=[]
    for l in range(3,len(Q)+1):
        for vs in it.combinations(Q.nodes(),l):
            q=Q.subgraph(vs)
            if all(d==2 for v,d in q.degree()) and nx.is_connected(q):
                circuits.append([i for i,(u,v) in enumerate(edges) if u in vs and v in vs])
    lines=[[len(Q),len(edges),len(circuits)],*edges,*[[len(c),*c] for c in circuits]]
    return '\n'.join(' '.join(map(str,row)) for row in lines)+'\n',edges

with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/'x.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(path/'x.cpp'),'-o',str(path/'x')],check=True)
    byn=defaultdict(lambda:[0]*4)
    for Q,mult,partition in cases:
        inp,edges=encode(Q)
        out=subprocess.check_output([str(path/'x')],input=inp,text=True).split()
        counts=list(map(int,out[:4]))
        for i,v in enumerate(counts): byn[len(Q)][i]+=mult*v
        if len(Q)==8 or counts[2]:
            print("partition",partition,"positive labels: admissible, irreducible, no (5:2), both",
                  counts,flush=True)
        for t in out[4:]:
            z,ir=map(int,t.split(':'))
            dv={e:(z//3**i)%3+1 for i,e in enumerate(edges)}
            print("unscaled miss; irreducible",ir,"original labels",
                  [0 if partition[u]==partition[v] else dv[tuple(sorted((partition[u],partition[v])))]
                   for u,v in E],flush=True)
    print("counts by number of uncontracted vertices",dict(sorted(byn.items())))
    print("totals",[sum(a[i] for a in byn.values()) for i in range(4)])
```
