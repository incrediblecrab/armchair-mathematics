```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from collections import Counter
import signal
import subprocess
import time
import networkx as nx

# Generate the tight completions first, then test all nine-mark patterns on
# them simultaneously. A proper induced subgraph of a connected subcubic
# graph cannot have a cubic component: such a component has no port to the
# rest of the graph. Thus only the very last deletion can need a cubic center.
work = Path(mkdtemp(prefix="tight32_", dir=".")).resolve()
print("Census directory:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using G=vector<U>;
U bit(int i){return U(1)<<i;}
U full(int n){return n==32?~U(0):bit(n)-1;}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
U component(const G& a,U b){
    U c=b,t=b;
    while(t){int v=lo(t);t&=t-1;U add=a[v]&~c;c|=add;t|=add;}
    return c;
}
bool connected(const G& a){return !a.empty() && component(a,1)==full(a.size());}

string refine(const G& a,vector<U> cells){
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
            for(int i=0;i<(int)sig.size();++i){
                if(!i||sig[i].first!=sig[i-1].first)next.push_back(sig[i].second);
                else next.back()|=sig[i].second;
            }
        }
        if(next.size()==cells.size())break;
        cells.swap(next);
    }
    int at=-1;
    for(int i=0;i<(int)cells.size();i++)
        if(pc(cells[i])>1 && (at<0||pc(cells[i])<pc(cells[at])))at=i;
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
        string x=refine(a,sub);if(best.empty()||x<best)best.swap(x);
    }
    return best;
}
string canon(const G& a){
    vector<string> comps;
    for(U todo=full(a.size());todo;){
        U c=component(a,todo&-todo);todo^=c;comps.push_back(refine(a,{c}));
    }
    sort(comps.begin(),comps.end());string s;for(auto& x:comps)s+=x;
    return s;
}
unordered_map<string,bool> plan;
bool planar(G a){
    // Suppress degree-two vertices, merging parallel edges. Each operation
    // preserves planarity in both directions. Only cubic kernels need a test.
    U active=full(a.size()),todo=active;
    while(todo){
        int v=lo(todo);U b=bit(v);todo^=b;U ns=a[v];
        if(pc(ns)>2)continue;
        active^=b;todo|=ns;
        for(U t=ns;t;t&=t-1)a[lo(t)]&=~b;
        if(pc(ns)==2){
            int x=lo(ns),y=lo(ns&(ns-1));
            a[x]|=bit(y);a[y]|=bit(x);
        }
        a[v]=0;
    }
    while(active){
        U c=component(a,active&-active);active^=c;
        if(pc(c)<=4)continue;
        string key=refine(a,{c});auto it=plan.find(key);
        if(it==plan.end()){
            vector<int> vs;for(U t=c;t;t&=t-1)vs.push_back(lo(t));
            cout<<"?";
            for(int v:vs){
                U row=0;for(int j=0;j<(int)vs.size();j++)if(a[v]&bit(vs[j]))row|=bit(j);
                cout<<" "<<row;
            }
            cout<<endl;int ans;if(!(cin>>ans))throw runtime_error("missing kernel answer");
            it=plan.emplace(move(key),bool(ans)).first;
        }
        if(!it->second)return false;
    }
    return true;
}
void isets(const G& a,U allowed,U used,int need,vector<U>& out){
    if(need==0){out.push_back(used);return;}
    while(pc(allowed)>=need){
        int v=lo(allowed);allowed^=bit(v);
        isets(a,allowed&~a[v],used|bit(v),need-1,out);
    }
}
bool misses(U ns,const vector<U>& sets){
    for(U s:sets)if(!(ns&s))return true;
    return false;
}

using Key=tuple<int,int,int>;
map<Key,vector<G>> memo;
string file(int n,int k,int D){return "g_"+to_string(n)+"_"+to_string(k)+"_"+to_string(D)+".bin";}
const vector<G>& gen(int,int,int);

template<class Accept>
void augment(const G& a,int d,int n,int k,int D,Accept accept){
    int m=a.size();array<int,32> deg{};U ports=0;
    int dem=0,room=0;
    for(int v=0;v<m;v++){
        deg[v]=pc(a[v]);
        if(deg[v]<3)ports|=bit(v);
        dem+=max(0,d-deg[v]);room+=3-deg[v];
    }
    if(dem>2*d || room<d*max(0,d-1))return;
    if(room+3+2*d-4*d>D)return; // D_new = room + 3 + d - 2*sum |chosen_i|, adjusted below
    vector<U> opts;
    if(d<=1)opts.push_back(0);
    if(d<=2)for(U s=ports;s;s&=s-1)opts.push_back(bit(lo(s)));
    for(U s=ports;s;s&=s-1)
        for(U t=(s&(s-1))&~a[lo(s)];t;t&=t-1)opts.push_back(bit(lo(s))|bit(lo(t)));
    vector<U> top,next;
    if(d>=2)isets(a,full(m),0,k-1,top);
    if(d==3)isets(a,full(m),0,k-2,next);
    array<U,3> chosen{};
    auto attach=[&](auto&& self,int j,int first,int num)->void{
        if(j==d){
            // Added d+1 vertices and d+num edges.
            if(room+3+d-2*num>D)return;
            for(int v=0;v<m;v++)if(deg[v]<d)return;
            if(d==3 && misses(chosen[0]|chosen[1]|chosen[2],next))return;
            G b=a;b.resize(n);
            for(int i=0;i<d;i++){
                int y=m+i;b[y]=chosen[i]|bit(n-1);b[n-1]|=bit(y);
                for(U t=chosen[i];t;t&=t-1)b[lo(t)]|=bit(y);
            }
            auto score=[&](int v){int z=0;for(U t=b[v];t;t&=t-1)z+=pc(b[lo(t)]);return z;};
            int s=score(n-1);
            for(int v=0;v<n-1;v++)if(pc(b[v])==d && score(v)<s)return;
            accept(b);return;
        }
        for(int l=first;l<(int)opts.size();l++){
            U t=opts[l];bool ok=true;
            for(U z=t;z;z&=z-1)if(deg[lo(z)]==3){ok=false;break;}
            if(!ok)continue;
            for(int i=0;i<j;i++)if(misses(t|chosen[i],top)){ok=false;break;}
            if(!ok)continue;
            chosen[j]=t;
            for(U z=t;z;z&=z-1)deg[lo(z)]++;
            self(self,j+1,l,num+pc(t));
            for(U z=t;z;z&=z-1)deg[lo(z)]--;
        }
    };
    attach(attach,0,0,0);
}
const vector<G>& gen(int n,int k,int D){
    D=min(D,3*max(n,0));
    Key id={n,k,D};if(memo.count(id))return memo.at(id);
    auto& out=memo[id];
    if(n==0 && k>=0 && D>=0){out.push_back({});return out;}
    if(n<=0||k<=0||D<0||3*n>8*k)return out;
    string f=file(n,k,D);
    ifstream in(f,ios::binary);
    if(in){
        uint64_t count=0;in.read((char*)&count,sizeof count);
        for(uint64_t j=0;j<count;j++){
            G g(n);in.read((char*)g.data(),n*sizeof(U));out.push_back(move(g));
        }
        if(!in)throw runtime_error("truncated cache");
        return out;
    }
    unordered_set<string> seen;
    for(int d=0;d<=min({2,k,n-1});d++){
        int m=n-d-1;
        // Core deficit <= parent deficit + 3*d - 3.
        for(const G& a:gen(m,k-1,D+3*d-3))
            augment(a,d,n,k,D,[&](const G& b){
                if(!planar(b))return;
                if(seen.insert(canon(b)).second)out.push_back(b);
            });
    }
    ofstream s(f+".part",ios::binary);uint64_t count=out.size();
    s.write((char*)&count,sizeof count);
    for(auto& g:out)s.write((char*)g.data(),n*sizeof(U));
    s.close();if(!s||rename((f+".part").c_str(),f.c_str()))throw runtime_error("cache write failed");
    if(n>=16)cout<<"level "<<n<<" "<<k<<" D<="<<D<<" classes "<<count<<endl;
    return out;
}
void target(int n,bool cubic){
    int k=3*n/8;string f="tight_"+to_string(n)+(cubic?"_c":"_nc")+".txt";
    unordered_set<string> seen;
    ofstream s(f+".part");
    auto keep=[&](const G& b){
        if(!connected(b))return;
        if(cubic && (!planar(b)||!seen.insert(canon(b)).second))return;
        for(U row:b)s<<row<<' ';s<<'\n';
    };
    if(cubic){
        if(k>=3)for(const G& a:gen(n-4,k-1,6))
            augment(a,3,n,k,0,keep);
    }else{
        // A tight graph has minimum degree >=2, hence deficit at most n.
        for(const G& a:gen(n,k,n))keep(a);
    }
    s.close();if(!s||rename((f+".part").c_str(),f.c_str()))throw runtime_error("target write failed");
    cout<<"completed "<<f<<endl;
    memo.clear();
}
int main(){
    for(int n:{8,16,24,32})for(bool cubic:{false,true})target(n,cubic);
}
'''
# With all d leaves having two core neighbors, the minimum possible new
# deficit is room+3-3*d (in particular a cubic target has room exactly six).
src = src.replace("if(room+3+2*d-4*d>D)return;", "if(room+3-3*d>D)return;")
(work/"census.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","census.cpp","-o","census"],cwd=work,check=True)
p = subprocess.Popen(["./census"],cwd=work,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                     text=True,bufsize=1)
def alarm(*args):
    raise TimeoutError
old = signal.signal(signal.SIGALRM,alarm)
signal.setitimer(signal.ITIMER_REAL,218)
queries = 0
try:
    for line in p.stdout:
        if not line.startswith("?"):
            print(line.rstrip(),flush=True)
            continue
        a = list(map(int,line[1:].split()))
        g = nx.Graph()
        g.add_nodes_from(range(len(a)))
        g.add_edges_from((i,j) for i in g for j in range(i) if a[i] & (1<<j))
        assert all(g.degree(v)==3 for v in g)
        p.stdin.write("1\n" if nx.check_planarity(g)[0] else "0\n")
        p.stdin.flush()
        queries += 1
    if p.wait():
        raise RuntimeError("generator failed")
except TimeoutError:
    print("Time slice ended; only atomically completed files count.",flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
    signal.signal(signal.SIGALRM,old)
    if p.poll() is None:
        p.kill()
    p.wait()
print("Distinct cubic kernels queried:",queries,flush=True)

from pysat.solvers import Solver
from pysat.card import CardEnc
from functools import lru_cache

def exact_test(a):
    n=len(a)
    F=(1<<n)-1
    @lru_cache(None)
    def alpha(p):
        if not p:
            return 0
        b=p&-p
        return max(alpha(p^b),1+alpha((p^b)&~a[b.bit_length()-1]))
    def maximizing(p):
        if not p:
            yield 0
            return
        b=p&-p
        v=b.bit_length()-1
        if alpha(p)==alpha(p^b):
            yield from maximizing(p^b)
        q=(p^b)&~a[v]
        if alpha(p)==1+alpha(q):
            for z in maximizing(q):
                yield z|b
    assert alpha(F)==3*n//8
    if n!=32:
        return
    maximum=list(maximizing(F))
    # Every distribution on eight maximum sets with uniform triple coverage
    # excludes ALL nine-mark obstructions. Try finding it as a shortcut;
    # if it does not exist, decide the nine-mark question itself.
    with Solver(name="g3") as sol:
        lits=[[1+n*j+v for j in range(8)] for v in range(n)]
        for v in range(n):
            for group in combinations(lits[v],6):
                sol.add_clause(list(group))
            for u in range(v):
                if a[v]>>u&1:
                    for j in range(8):
                        sol.add_clause([-lits[v][j],-lits[u][j]])
        for j in range(8):
            sol.add_clause([lits[0][j] if j<3 else -lits[0][j]])
        sol.conf_budget(3000)
        if sol.solve_limited():
            model=set(sol.get_model())
            cover=[sum(1<<v for v in range(n) if lits[v][j] in model) for j in range(8)]
            assert set(cover)<=set(maximum)
            assert all(sum((s>>v)&1 for s in cover)==3 for v in range(n))
            return "eight-set certificate"
    with Solver(name="g3",bootstrap_with=CardEnc.equals(list(range(1,33)),9).clauses) as sol:
        while sol.solve():
            model=set(sol.get_model())
            S=sum(1<<v for v in range(n) if v+1 in model)
            bad=max(maximum,key=lambda I:(I&S).bit_count())
            if (bad&S).bit_count()<=3:
                @lru_cache(None)
                def mw(p):
                    if not p:return 0
                    b=p&-p
                    return max(mw(p^b),6+bool(b&S)+mw((p^b)&~a[b.bit_length()-1]))
                M=mw(F)
                assert 8*M<603
                print("SEPARATOR",[(i,j) for i in range(n) for j in range(i) if a[i]>>j&1],
                      "S",[i for i in range(n) if S>>i&1],"M",M,flush=True)
                return "separator"
            for t in combinations([v+1 for v in range(n) if bad>>v&1],4):
                sol.add_clause([-z for z in t])
    return "exact nine-set UNSAT"

stop=time.monotonic()+42
for f in sorted(work.glob("tight_*.txt")):
    graphs=[tuple(map(int,line.split())) for line in f.read_text().splitlines()]
    status=Counter()
    for a in graphs:
        if time.monotonic()>stop:
            break
        status[exact_test(a) or "alpha verified"]+=1
    print(f.name,"connected tight classes",len(graphs),"tested",dict(status),flush=True)
```
