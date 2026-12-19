```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess
import time

# Any independent four marks suffice, even when alpha(G[S]) > 4.
# Their residual graph must have 16, 17, or 18 vertices and alpha <= 7.
work = Path(mkdtemp(prefix="nine_marks_", dir=".")).resolve()
print("Private census directory:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define HAS_PLANAR 1
#else
#define HAS_PLANAR 0
#endif
using namespace std;
using U=uint32_t;
using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}
U full(int n){return bit(n)-1;}
bool planar(const G& a){
#if HAS_PLANAR
    using B=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;
    B b(a.size());
    for(int v=0;v<(int)a.size();v++)
        for(U t=a[v]&full(v);t;t&=t-1) boost::add_edge(v,lo(t),b);
    return boost::boyer_myrvold_planarity_test(b);
#else
    return true;
#endif
}
string cellcode(const G& a,vector<U> cells){
    for(;;){
        vector<U> next;
        for(U c:cells){
            if(!(c&(c-1))){next.push_back(c);continue;}
            vector<pair<uint64_t,U>> sig;
            for(U t=c;t;t&=t-1){
                int v=lo(t);uint64_t s=0;
                for(U h:cells)s=(s<<2)|pc(a[v]&h);
                sig.push_back({s,bit(v)});
            }
            sort(sig.begin(),sig.end());
            uint64_t prev=~uint64_t(0);
            for(auto [s,b]:sig){
                if(s!=prev)next.push_back(b);else next.back()|=b;
                prev=s;
            }
        }
        if(next.size()==cells.size())break;
        cells.swap(next);
    }
    int at=-1;
    for(int i=0;i<(int)cells.size();i++)
        if(pc(cells[i])>1 && (at<0 || pc(cells[i])<pc(cells[at])))at=i;
    if(at<0){
        string out(1,char(cells.size()));unsigned byte=0;int pos=0;
        for(int i=0;i<(int)cells.size();i++)for(int j=0;j<i;j++){
            byte|=unsigned(bool(a[lo(cells[i])]&cells[j]))<<pos;
            if(++pos==8){out.push_back(char(byte));byte=0;pos=0;}
        }
        if(pos)out.push_back(char(byte));
        return out;
    }
    U c=cells[at],tried=0;string best;
    for(U t=c;t;t&=t-1){
        int v=lo(t);U b=bit(v);bool twin=false;
        for(U s=tried;s;s&=s-1){
            int u=lo(s);
            if(!((a[u]^a[v])&~(bit(u)|b))){twin=true;break;}
        }
        if(twin)continue;
        tried|=b;auto sub=cells;sub[at]=b;
        sub.insert(sub.begin()+at+1,c^b);
        string x=cellcode(a,sub);if(best.empty()||x<best)best.swap(x);
    }
    return best;
}
string canon(const G& a){
    vector<string> comps;
    for(U todo=full(a.size());todo;){
        U c=todo&-todo,fr=c;
        while(fr){
            int v=lo(fr);fr&=fr-1;U add=a[v]&~c;c|=add;fr|=add;
        }
        todo^=c;comps.push_back(cellcode(a,{c}));
    }
    sort(comps.begin(),comps.end());string s;for(auto& x:comps)s+=x;
    return s;
}
void isets(const G& a,U allowed,U used,int need,vector<U>& out){
    if(need==0){out.push_back(used);return;}
    while(pc(allowed)>=need){
        int v=lo(allowed);allowed^=bit(v);
        isets(a,allowed&~a[v],used|bit(v),need-1,out);
    }
}
bool misses(U neighbors,const vector<U>& sets){
    for(U s:sets)if(!(s&neighbors))return true;
    return false;
}
map<pair<int,int>,vector<G>> memo;
string file(int n,int k){return "core_"+to_string(n)+"_"+to_string(k)+".txt";}
const vector<G>& gen(int n,int k){
    auto id=make_pair(n,k);
    if(memo.count(id))return memo.at(id);
    auto& out=memo[id];
    if(n==0 && k>=0){out.push_back({});return out;}
    if(n<0||k<=0||3*n>8*k)return out;
    ifstream in(file(n,k));
    if(in){
        size_t count;in>>count;
        for(size_t j=0;j<count;j++){
            G g(n);for(U& x:g)if(!(in>>x))throw runtime_error("truncated cache");
            out.push_back(move(g));
        }
        return out;
    }
    auto start=chrono::steady_clock::now();
    unordered_set<string> seen;
    for(int d=0;d<=min({3,k,n-1});d++){
        int m=n-d-1;
        for(const G& a:gen(m,k-1)){
            array<int,32> deg{};U ports=0;int demand=0,room=0;
            for(int v=0;v<m;v++){
                deg[v]=pc(a[v]);
                if(deg[v]<3)ports|=bit(v);
                demand+=max(0,d-deg[v]);room+=3-deg[v];
            }
            if(demand>2*d || room<d*max(0,d-1))continue;
            vector<U> opts;
            if(d<=1)opts.push_back(0);
            if(d<=2)for(U s=ports;s;s&=s-1)opts.push_back(bit(lo(s)));
            for(U s=ports;s;s&=s-1){
                int u=lo(s);
                for(U t=(s&(s-1))&~a[u];t;t&=t-1)opts.push_back(bit(u)|bit(lo(t)));
            }
            vector<U> top,next;
            if(d>=2)isets(a,full(m),0,k-1,top);
            if(d==3)isets(a,full(m),0,k-2,next);
            array<U,3> chosen{};
            auto attach=[&](auto&& self,int j,int first)->void{
                if(j==d){
                    for(int v=0;v<m;v++)if(deg[v]<d)return;
                    if(d==3 && misses(chosen[0]|chosen[1]|chosen[2],next))return;
                    G b=a;b.resize(n);
                    for(int i=0;i<d;i++){
                        int leaf=m+i;
                        b[leaf]=chosen[i]|bit(n-1);b[n-1]|=bit(leaf);
                        for(U t=chosen[i];t;t&=t-1)b[lo(t)]|=bit(leaf);
                    }
                    // Select a minimum-degree center with minimum neighbor-degree sum.
                    auto score=[&](int v){int z=0;for(U t=b[v];t;t&=t-1)z+=pc(b[lo(t)]);return z;};
                    int s=score(n-1);
                    for(int v=0;v<n-1;v++)if(pc(b[v])==d && score(v)<s)return;
                    if(seen.insert(canon(b)).second && planar(b))out.push_back(move(b));
                    return;
                }
                for(int l=first;l<(int)opts.size();l++){
                    U t=opts[l];bool ok=true;
                    for(U u=t;u;u&=u-1)if(deg[lo(u)]==3){ok=false;break;}
                    if(!ok)continue;
                    for(int i=0;i<j;i++)if(misses(t|chosen[i],top)){ok=false;break;}
                    if(!ok)continue;
                    chosen[j]=t;
                    for(U u=t;u;u&=u-1)deg[lo(u)]++;
                    self(self,j+1,l);
                    for(U u=t;u;u&=u-1)deg[lo(u)]--;
                }
            };
            attach(attach,0,0);
        }
    }
    string f=file(n,k);ofstream save(f+".part");save<<out.size()<<'\n';
    for(auto& g:out){for(U x:g)save<<x<<' ';save<<'\n';}
    save.close();if(!save||rename((f+".part").c_str(),f.c_str()))throw runtime_error("cache write failed");
    cout<<"n="<<n<<" alpha<="<<k<<" classes="<<out.size()<<" seconds="
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    return out;
}
int main(){
    cout<<"planarity filter compiled: "<<HAS_PLANAR<<endl;
    for(int n:{18,17,16})gen(n,7);
}
'''
(work/"core.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","core.cpp","-o","core"],cwd=work,check=True)
try:
    p = subprocess.run(["./core"], cwd=work, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=252)
    print(p.stdout.decode(),flush=True)
    p.check_returncode()
except subprocess.TimeoutExpired as e:
    print((e.stdout or b"").decode(),"Time limit; only completed files count.",flush=True)

# Compare every small completed census to the independent NetworkX atlas.
import networkx as nx
from collections import Counter
atlas = Counter()
for g in nx.graph_atlas_g():
    if not len(g) or max(dict(g.degree()).values())>3 or any(nx.triangles(g).values()):
        continue
    if not nx.check_planarity(g)[0]:
        continue
    a = max(map(len,nx.find_cliques(nx.complement(g))))
    for k in range(a,8):
        atlas[len(g),k] += 1
checked = []
for f in sorted(work.glob("core_*_*.txt")):
    _,n,k = f.stem.split("_")
    n,k = int(n),int(k)
    if n<=7:
        with f.open() as stream:
            count = int(next(stream))
            if "#define HAS_PLANAR 1" in src and count != atlas[n,k]:
                # Without Boost the generated superset may contain nonplanar graphs.
                count = 0
                for line in stream:
                    rows = list(map(int,line.split()))
                    g = nx.Graph()
                    g.add_nodes_from(range(n))
                    g.add_edges_from((i,j) for i in range(n) for j in range(i)
                                     if rows[i] & (1<<j))
                    count += nx.check_planarity(g)[0]
            assert count == atlas[n,k], (n,k,count,atlas[n,k])
            checked.append((n,k))
print("Independent small-census checks:",len(checked))
```
