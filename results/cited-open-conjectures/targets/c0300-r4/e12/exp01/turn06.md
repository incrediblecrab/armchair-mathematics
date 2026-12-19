```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm
import subprocess
import signal
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

# In the remaining connected cubic girth-five case, Euler gives 18 faces
# and at least 12 pentagonal faces. Their >=60 edge incidences exceed 48,
# so two pentagonal faces share an edge. A length-five facial walk here
# is a simple cycle (minimum degree three, girth five). Shared edges of
# two distinct faces form a matching by cubicity. Two disjoint shared
# edges would have a one-edge connector on the second pentagon; it would
# have to be an edge of the first pentagon, since that cycle has no chord.
# Thus the two faces share just uv, with paths u-a-b-c-v and u-d-e-f-v.
#
# Q={a,c,d,f} is independent by girth. Its closed neighborhood contains
# the eight motif vertices and 3 or 4 exterior vertices: only a,f or c,d
# can share an exterior neighbor, and two coincidences leave a 22-core,
# contradicting alpha(core)<=8. A single coincidence is unique up to
# symmetry. This gives a 20- or 21-core, including disconnected cores.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using G=vector<U>;
U bit(int i){return U(1)<<i;}
U all(int n){return n==32?~U(0):bit(n)-1;}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
void edge(G& a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
U comp(const G& a,U b){
    U c=b,t=b;while(t){int i=lo(t);t&=t-1;U z=a[i]&~c;c|=z;t|=z;}return c;
}
string ref(const G& a,vector<U> cells){
    for(;;){
        vector<U> nc;
        for(U c:cells){
            if(!(c&(c-1))){nc.push_back(c);continue;}
            vector<pair<uint64_t,U>> sig;
            for(U t=c;t;t&=t-1){
                int v=lo(t);uint64_t w=0;
                for(U h:cells)w=(w<<2)|pc(a[v]&h);
                sig.push_back({w,bit(v)});
            }
            sort(sig.begin(),sig.end());
            for(int j=0;j<int(sig.size());j++){
                if(!j||sig[j].first!=sig[j-1].first)nc.push_back(sig[j].second);
                else nc.back()|=sig[j].second;
            }
        }
        if(nc.size()==cells.size())break;
        nc.swap(cells);
    }
    int at=-1;
    for(int i=0;i<int(cells.size());i++)
        if(pc(cells[i])>1 && (at<0||pc(cells[i])<pc(cells[at])))at=i;
    if(at<0){
        string s(1,char(cells.size()));int j=0,x=0;
        for(int i=0;i<int(cells.size());i++)for(int l=0;l<i;l++){
            x|=int(bool(a[lo(cells[i])]&cells[l]))<<j;
            if(++j==8){s+=char(x);j=x=0;}
        }
        if(j)s+=char(x);return s;
    }
    string best;U c=cells[at],seen=0;
    for(U t=c;t;t&=t-1){
        int v=lo(t);U b=bit(v);bool twin=false;
        for(U z=seen;z;z&=z-1)
            if(!((a[lo(z)]^a[v])&~(b|bit(lo(z))))){twin=true;break;}
        if(twin)continue;
        seen|=b;auto sub=cells;sub[at]=b;sub.insert(sub.begin()+at+1,c^b);
        auto s=ref(a,sub);if(best.empty()||s<best)best.swap(s);
    }
    return best;
}
string canon(const G& a){
    vector<string> ss;
    for(U t=all(a.size());t;){U c=comp(a,t&-t);t^=c;ss.push_back(ref(a,{c}));}
    sort(ss.begin(),ss.end());string s;for(auto& x:ss)s+=x;return s;
}
void isets(const G& a,U p,U s,int need,vector<U>& out){
    if(!need){out.push_back(s);return;}
    while(pc(p)>=need){int v=lo(p);p^=bit(v);isets(a,p&~a[v],s|bit(v),need-1,out);}
}
map<tuple<int,int,int>,vector<G>> memo;
const vector<G>& gen(int n,int k,int D){
    D=min(D,3*max(0,n));auto id=make_tuple(n,k,D);
    if(memo.count(id))return memo.at(id);
    auto& out=memo[id];
    if(n==0&&k>=0&&D>=0){out.push_back({});return out;}
    if(n<=0||k<=0||D<0||3*n>8*k)return out;
    unordered_set<string> seen;
    // Delete a minimum-degree center and all its neighbors. No proper
    // induced subgraph of a connected cubic target has a cubic component.
    // HT is used only to prune blocks that cannot occur in a planar target.
    for(int d=0;d<=min({2,k,n-1});d++){
        int m=n-d-1;
        for(const G& a:gen(m,k-1,D+3*d-3)){
            int room=3*m,dem=0;U ports=0;
            for(int v=0;v<m;v++){
                int z=pc(a[v]);room-=z;dem+=max(0,d-z);
                if(z<3)ports|=bit(v);
            }
            if(dem>2*d||room+3-3*d>D)continue;
            vector<U> opt;
            if(d<=1)opt.push_back(0);
            for(U t=ports;t;t&=t-1){
                int u=lo(t);opt.push_back(bit(u));
                for(U s=(t&(t-1))&~a[u];s;s&=s-1)
                    if(!(a[u]&a[lo(s)]))opt.push_back(bit(u)|bit(lo(s)));
            }
            vector<U> top;if(d==2)isets(a,all(m),0,k-1,top);
            auto add=[&](U x,U y){
                if(room+3+d-2*(pc(x)+pc(y))>D)return;
                if(d==2){
                    if(x&y)return;
                    for(U t:top)if(!(t&(x|y)))return;
                }
                G b=a;b.resize(n);
                for(int j=0;j<d;j++){
                    U t=j?y:x;int w=m+j;edge(b,w,n-1);
                    for(;t;t&=t-1)edge(b,w,lo(t));
                }
                int score=0;for(U t=b.back();t;t&=t-1)score+=pc(b[lo(t)]);
                for(int v=0;v<n-1;v++){
                    if(pc(b[v])<d)return;
                    if(pc(b[v])==d){
                        int z=0;for(U t=b[v];t;t&=t-1)z+=pc(b[lo(t)]);
                        if(z<score)return;
                    }
                }
                if(seen.insert(canon(b)).second)out.push_back(move(b));
            };
            if(!d)add(0,0);
            if(d==1)for(U x:opt)add(x,0);
            if(d==2)for(int j=0;j<int(opt.size());j++)
                for(int l=j;l<int(opt.size());l++)add(opt[j],opt[l]);
        }
    }
    return out;
}
map<int,vector<G>> patches(int m){
    int P=8+m;G p(P);
    for(auto [u,v]:vector<pair<int,int>>{{0,1},{0,2},{2,3},{3,4},{4,1},
          {0,5},{5,6},{6,7},{7,1},{2,8},{4,9},{5,10},{7,m==3?8:11}})
        edge(p,u,v);
    vector<pair<int,int>> options;
    for(int i=0;i<P;i++)for(int j=0;j<i;j++)
        if(pc(p[i])<3&&pc(p[j])<3&&!(p[i]&bit(j)))options.push_back({i,j});
    map<int,vector<G>> by;unordered_set<string> seen;
    auto rec=[&](auto&& self,int start)->void{
        if(seen.insert(canon(p)).second){
            int D=3*P;for(U z:p)D-=pc(z);by[D].push_back(p);
        }
        for(int l=start;l<int(options.size());l++){
            auto [i,j]=options[l];
            if(pc(p[i])==3||pc(p[j])==3||(p[i]&p[j]))continue;
            bool ok=true;for(U z=p[i];z;z&=z-1)if(p[lo(z)]&p[j])ok=false;
            if(!ok)continue;
            edge(p,i,j);self(self,l+1);p[i]^=bit(j);p[j]^=bit(i);
        }
    };
    rec(rec,0);return by;
}
unordered_set<string> finals;
uint64_t pairs_checked=0,full_maps=0;
void complete(const G& h,const vector<G>& pp){
    int n=h.size();vector<int> ports;U portset=0;
    for(int v=0;v<n;v++)if(pc(h[v])<3){ports.push_back(v);portset|=bit(v);}
    int B=ports.size(),F=(1<<B)-1;
    vector<int> best(F+1);
    auto trace=[&](auto&& self,U allowed,int size,int mark)->void{
        best[mark]=max(best[mark],size);
        while(allowed){
            int v=lo(allowed);allowed^=bit(v);
            int m=(portset&bit(v))?1<<pc(portset&all(v)):0;
            self(self,allowed&~h[v],size+1,mark|m);
        }
    };
    trace(trace,all(n),0,0);
    for(int i=0;i<B;i++)for(int s=0;s<=F;s++)if(s&(1<<i))
        best[s]=max(best[s],best[s^(1<<i)]);
    if(best[F]!=8)throw runtime_error("core alpha");
    vector<vector<int>> dist(9,vector<int>(F+1,99));
    for(int b=0;b<=8;b++)for(int s=F;s>=0;s--){
        if(best[F^s]<=b)dist[b][s]=0;
        else for(U t=F^s;t;t&=t-1)dist[b][s]=min(dist[b][s],1+dist[b][s|(t&-t)]);
    }
    vector<int> cap(B);vector<U> to_core(F+1),neighbor(F+1);
    for(int i=0;i<B;i++)cap[i]=3-pc(h[ports[i]]);
    for(int s=1;s<=F;s++){
        int i=lo(s),t=s&(s-1);
        to_core[s]=to_core[t]|bit(ports[i]);neighbor[s]=neighbor[t]|h[ports[i]];
    }
    for(const G& p:pp){
        pairs_checked++;
        int P=p.size();vector<int> rows;
        for(int i=0;i<P;i++)if(pc(p[i])<3)rows.push_back(i);
        int R=rows.size();
        vector<int> deg(R),slots(1<<R);
        for(int i=0;i<R;i++)deg[i]=3-pc(p[rows[i]]);
        for(int s=1;s<(1<<R);s++)slots[s]=slots[s&(s-1)]+deg[lo(s)];
        map<int,int> req;
        for(int s=1;s<(1<<P);s++){
            int t=pc(s);if(t<=4)continue;
            bool ok=true;for(U z=s;z;z&=z-1)if(s&p[lo(z)]){ok=false;break;}
            if(!ok)continue;
            int r=0;for(int i=0;i<R;i++)if(s&bit(rows[i]))r|=1<<i;
            if(!req.count(r)||req[r]>12-t)req[r]=12-t;
        }
        bool impossible=false;vector<pair<int,int>> rules;
        for(auto [r,b]:req){
            if(b<0||dist[b][0]>slots[r]){impossible=true;break;}
            bool dominated=false;
            for(auto [s,c]:req)if(s!=r && !(s&~r) && c<=b)dominated=true;
            if(!dominated)rules.push_back({r,b});
        }
        if(impossible)continue;
        vector<int> order(R);
        for(int i=0;i<R;i++)order[i]=i;
        auto priority=[&](int i){
            int v=0;for(auto [r,b]:rules)if(r&bit(i))v+=100/(1+slots[r]-dist[b][0]);
            return v;
        };
        stable_sort(order.begin(),order.end(),[&](int a,int b){return priority(a)>priority(b);});
        vector<int> adj(R);vector<vector<int>> opts(R);
        for(int i=0;i<R;i++)for(int s=1;s<=F;s++){
            if(pc(s)!=deg[i])continue;
            if(pc(s)==2){
                int x=ports[lo(s)],y=ports[lo(s&(s-1))];
                if((h[x]&bit(y))||(h[x]&h[y]))continue;
            }
            opts[i].push_back(s);
        }
        auto assign=[&](auto&& self,int j,int done)->void{
            int free=0;for(int i=0;i<B;i++)if(cap[i])free|=1<<i;
            for(auto [r,b]:rules){
                int blocked=0;for(U z=r&done;z;z&=z-1)blocked|=adj[lo(z)];
                if(dist[b][blocked]>slots[r&~done] || best[F&~(blocked|free)]>b)return;
            }
            if(j==R){
                if(free)throw runtime_error("incomplete map");
                full_maps++;
                G g=h;g.resize(32);
                for(int i=0;i<P;i++)for(U z=p[i]&all(i);z;z&=z-1)edge(g,n+i,n+lo(z));
                for(int i=0;i<R;i++)for(U z=adj[i];z;z&=z-1)edge(g,n+rows[i],ports[lo(z)]);
                if(comp(g,1)!=all(32))return;
                if(finals.insert(canon(g)).second){
                    cout<<"G";for(U z:g)cout<<" "<<z;cout<<endl;
                }
                return;
            }
            int i=order[j],v=rows[i];
            for(int s:opts[i]){
                if(s&~free)continue;
                bool ok=true;
                for(U z=done;z;z&=z-1){
                    int q=lo(z),w=rows[q],t=adj[q];U common=s&t;
                    if((common && ((p[v]&bit(w))||(p[v]&p[w]))) || pc(common)>1 ||
                       ((p[v]&bit(w))&&(neighbor[s]&to_core[t]))){ok=false;break;}
                }
                if(!ok)continue;
                adj[i]=s;for(U z=s;z;z&=z-1)cap[lo(z)]--;
                self(self,j+1,done|bit(i));
                for(U z=s;z;z&=z-1)cap[lo(z)]++;
            }
        };
        assign(assign,0,0);
    }
}
int main(int argc,char** argv){
    int n=stoi(argv[2]),m=24-n,D=(m==4?10:7);
    auto pp=patches(m);
    if(string(argv[1])=="cores"){
        auto& gs=gen(n,8,D);ofstream out("raw.txt");
        for(auto& g:gs){
            int d=3*n;for(U r:g)d-=pc(r);
            if(!pp.count(d))continue;
            for(U r:g)out<<r<<" ";out<<"\n";
        }
        cout<<"n "<<n<<" unfiltered pool "<<gs.size()<<" patch classes by deficit:";
        for(auto& [d,v]:pp)cout<<" "<<d<<":"<<v.size();cout<<endl;
    }else{
        ifstream in("cofacial.txt");G h(n);
        while(in>>h[0]){
            for(int i=1;i<n;i++)if(!(in>>h[i]))throw runtime_error("input");
            int d=3*n;for(U r:h)d-=pc(r);
            complete(h,pp.at(d));
        }
        cout<<"n "<<n<<" core-patch pairs "<<pairs_checked<<" complete tight girth-five maps "
            <<full_maps<<" distinct connected before planarity "<<finals.size()<<endl;
    }
}
'''

def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((i,j) for i in range(len(a)) for j in range(i) if a[i]>>j&1)
    return g

def test(a):
    F=(1<<32)-1
    @lru_cache(None)
    def alpha(p):
        if not p:return 0
        b=p&-p
        return max(alpha(p^b),1+alpha((p^b)&~a[b.bit_length()-1]))
    def maximum(p):
        if not p:
            yield 0
            return
        b=p&-p;q=(p^b)&~a[b.bit_length()-1]
        if alpha(p)==alpha(p^b):yield from maximum(p^b)
        if alpha(p)==1+alpha(q):
            for z in maximum(q):yield z|b
    assert alpha(F)==12
    mm=list(maximum(F))
    A=np.array([[(z>>v)&1 for z in mm] for v in range(32)],dtype=float)
    res=linprog(np.zeros(len(mm)),A_eq=A,b_eq=np.full(32,3/8),method="highs")
    if res.success:
        ix=np.flatnonzero(res.x>1e-10)
        nums=[Fraction(float(res.x[i])).limit_denominator(10**7) for i in ix]
        T=lcm(*(q.denominator for q in nums)); mult=[int(q*T) for q in nums]
        if (min(mult)>0 and sum(mult)==T and
            all(8*sum(h for i,h in zip(ix,mult) if mm[i]>>v&1)==3*T for v in range(32))):
            return ("exact cover",T)
    with Solver(name="g3",bootstrap_with=CardEnc.equals(list(range(1,33)),9).clauses) as sol:
        while sol.solve():
            model=set(sol.get_model())
            S=sum(1<<v for v in range(32) if v+1 in model)
            z=max(mm,key=lambda I:(I&S).bit_count())
            if (z&S).bit_count()<=3:
                @lru_cache(None)
                def mw(p):
                    if not p:return 0
                    b=p&-p
                    return max(mw(p^b),6+bool(b&S)+mw((p^b)&~a[b.bit_length()-1]))
                M=mw(F)
                assert 8*M<603
                print("SEPARATOR",sorted(graph(a).edges()),"S",[v for v in range(32) if S>>v&1],
                      "M",M,flush=True)
                return ("separator",M)
            for c in combinations([v+1 for v in range(32) if z>>v&1],4):
                sol.add_clause([-i for i in c])
    return ("nine-set UNSAT",0)

def alarm(*args):raise TimeoutError
signal.signal(signal.SIGALRM,alarm)
signal.setitimer(signal.ITIMER_REAL,285)
try:
    with TemporaryDirectory(prefix="pentagons_",dir=".") as name:
        work=Path(name).resolve()
        (work/"enum.cpp").write_text(src)
        subprocess.run(["c++","-std=c++17","-O3","enum.cpp","-o","enum"],cwd=work,check=True)
        for n in (21,20):
            subprocess.run(["./enum","cores",str(n)],cwd=work,check=True)
            total=Counter();passed=Counter()
            with (work/"raw.txt").open() as raw,(work/"cofacial.txt").open("w") as out:
                for line in raw:
                    a=tuple(map(int,line.split()))
                    D=3*n-sum(z.bit_count() for z in a);total[D]+=1
                    h=graph(a)
                    ports=[v for v in h if h.degree(v)<3]
                    h.add_node(n);h.add_edges_from((v,n) for v in ports)
                    # Contracting the whole connected patch gives this apex minor.
                    if nx.is_connected(h) and nx.check_planarity(h)[0]:
                        passed[D]+=1;out.write(line)
            print("n",n,"tested by deficit",dict(sorted(total.items())),
                  "cofacial",dict(sorted(passed.items())),flush=True)
            status=Counter();nonplanar=0
            p=subprocess.Popen(["./enum","complete",str(n)],cwd=work,stdout=subprocess.PIPE,text=True)
            try:
                for line in p.stdout:
                    if not line.startswith("G "):
                        print(line.rstrip(),flush=True)
                        continue
                    a=tuple(map(int,line[2:].split()));g=graph(a)
                    assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}
                    assert not any(nx.triangles(g).values())
                    assert all((a[i]&a[j]).bit_count()<2 for i in range(32) for j in range(i))
                    if nx.check_planarity(g)[0]:
                        status[test(a)]+=1
                    else:
                        nonplanar+=1
                assert p.wait()==0
            finally:
                if p.poll() is None:p.kill()
                p.wait()
            print("COMPLETE n",n,"nonplanar completions",nonplanar,
                  "connected planar certificates",sorted(status.items()),flush=True)
except TimeoutError:
    print("Time slice ended; only stages marked COMPLETE have finished.",flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
```
