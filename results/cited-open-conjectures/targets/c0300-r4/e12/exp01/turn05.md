```python
from pathlib import Path
from tempfile import mkdtemp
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
from pysat.solvers import Solver
from pysat.card import CardEnc

# A connected cubic planar graph has a cycle of length at most five.
# Take a shortest cycle C of length L=4 or 5 and select vertices 0 and 2.
# Their closed neighborhood consists of C and their two off-cycle neighbors.
# Coincident off-cycle neighbors for L=4 leave 27 vertices of alpha <=10,
# impossible by HT; for L=5 they create a shorter cycle. The only optional
# internal edge of the patch is the edge joining the two off-cycle neighbors.
work = Path(mkdtemp(prefix="cycle_patch32_", dir=".")).resolve()
old = Path("tight32_iadrarjj").resolve()
print("Work directory:", work.name, "prior core cache present:", old.is_dir(), flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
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
using U=uint32_t; using G=vector<U>;
U bit(int i){return U(1)<<i;}
U all(int n){return n==32?~U(0):bit(n)-1;}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
U comp(const G& a,U b){
    U c=b,t=b;
    while(t){int i=lo(t);t&=t-1;U z=a[i]&~c;c|=z;t|=z;}
    return c;
}
bool square(const G& a){
    for(int i=0;i<int(a.size());i++)for(int j=0;j<i;j++)
        if(pc(a[i]&a[j])>=2)return true;
    return false;
}
string refcode(const G& a,vector<U> cells){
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
        auto s=refcode(a,sub);if(best.empty()||s<best)best.swap(s);
    }
    return best;
}
string canon(const G& a){
    vector<string> ss;
    for(U t=all(a.size());t;){U c=comp(a,t&-t);t^=c;ss.push_back(refcode(a,{c}));}
    sort(ss.begin(),ss.end());string s;for(auto& x:ss)s+=x;return s;
}
unordered_map<string,bool> plan;
bool planar(G a){
    U active=all(a.size()),todo=active;
    while(todo){
        int v=lo(todo);U b=bit(v);todo^=b;U ns=a[v];
        if(pc(ns)>2)continue;
        active^=b;todo|=ns;
        for(U t=ns;t;t&=t-1)a[lo(t)]&=~b;
        if(pc(ns)==2){int x=lo(ns),y=lo(ns&(ns-1));a[x]|=bit(y);a[y]|=bit(x);}
        a[v]=0;
    }
    while(active){
        U c=comp(a,active&-active);active^=c;if(pc(c)<=4)continue;
        string key=refcode(a,{c});auto it=plan.find(key);
        if(it==plan.end()){
            vector<int> vs;for(U t=c;t;t&=t-1)vs.push_back(lo(t));
            cout<<"?";
            for(int v:vs){
                U row=0;for(int j=0;j<int(vs.size());j++)if(a[v]&bit(vs[j]))row|=bit(j);
                cout<<" "<<row;
            }
            cout<<endl;int ans;if(!(cin>>ans))throw runtime_error("oracle");
            it=plan.emplace(move(key),bool(ans)).first;
        }
        if(!it->second)return false;
    }
    return true;
}
void isets(const G& a,U p,U s,int need,vector<U>& out){
    if(!need){out.push_back(s);return;}
    while(pc(p)>=need){int v=lo(p);p^=bit(v);isets(a,p&~a[v],s|bit(v),need-1,out);}
}
int L;string old;
map<tuple<int,int,int>,vector<G>> memo;
const vector<G>& gen(int n,int k,int D){
    D=min(D,3*max(0,n));auto id=make_tuple(n,k,D);
    if(memo.count(id))return memo.at(id);
    auto& out=memo[id];
    if(n==0&&k>=0&&D>=0){out.push_back({});return out;}
    if(n<=0||k<=0||D<0||3*n>8*k)return out;
    for(int d0=D;d0<=3*n;d0++){
        string f=old+"/g_"+to_string(n)+"_"+to_string(k)+"_"+to_string(d0)+".bin";
        ifstream in(f,ios::binary);if(!in)continue;
        uint64_t count=0;in.read((char*)&count,sizeof count);
        for(uint64_t j=0;j<count;j++){
            G a(n);in.read((char*)a.data(),n*sizeof(U));
            int room=3*n;for(U r:a)room-=pc(r);
            if(room<=D && (L==4||!square(a)))out.push_back(move(a));
        }
        if(!in)throw runtime_error("truncated prior cache");
        return out;
    }
    unordered_set<string> seen;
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
                    if(L==4||!(a[u]&a[lo(s)]))opt.push_back(bit(u)|bit(lo(s)));
            }
            vector<U> top;if(d==2)isets(a,all(m),0,k-1,top);
            auto add=[&](U x,U y){
                if(room+3+d-2*(pc(x)+pc(y))>D)return;
                if(d==2){
                    if(L==5&&(x&y))return;
                    for(U t=x&y;t;t&=t-1)if(pc(a[lo(t)])>=2)return;
                    for(U t:top)if(!(t&(x|y)))return;
                }
                G b=a;b.resize(n);
                for(int j=0;j<d;j++){
                    U t=j?y:x;int w=m+j;b[w]=t|bit(n-1);b[n-1]|=bit(w);
                    for(;t;t&=t-1)b[lo(t)]|=bit(w);
                }
                int score=0;for(U t=b.back();t;t&=t-1)score+=pc(b[lo(t)]);
                for(int v=0;v<n-1;v++){
                    if(pc(b[v])<d)return;
                    if(pc(b[v])==d){
                        int z=0;for(U t=b[v];t;t&=t-1)z+=pc(b[lo(t)]);
                        if(z<score)return;
                    }
                }
                if(!planar(b))return;
                if(seen.insert(canon(b)).second)out.push_back(move(b));
            };
            if(!d)add(0,0);
            if(d==1)for(U x:opt)add(x,0);
            if(d==2)for(int j=0;j<int(opt.size());j++)
                for(int l=j;l<int(opt.size());l++)add(opt[j],opt[l]);
        }
    }
    if(n>=17)cout<<"core level "<<n<<" "<<k<<" "<<D<<" : "<<out.size()<<endl;
    return out;
}
void edge(G& a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
void run(){
    int n=30-L,P=L+2;
    const auto& cores=gen(n,10,L+2);
    cout<<"L="<<L<<" core pool "<<cores.size()<<endl;
    unordered_set<string> seen;
    array<uint64_t,2> counts{},assign{},simple{},tight{},passed{};
    for(auto& h:cores){
        vector<int> slots,ports;array<int,32> pos{};
        for(int v=0;v<n;v++)if(pc(h[v])<3){
            pos[v]=ports.size();ports.push_back(v);
            for(int t=pc(h[v]);t<3;t++)slots.push_back(v);
        }
        int D=slots.size(),extra=(D==L);
        if(D!=L&&D!=L+2)continue;
        counts[extra]++;
        int B=ports.size();vector<int> best(1<<B,0);
        for(int t:{9,10}){
            vector<U> sets;isets(h,all(n),0,t,sets);
            for(U s:sets){
                int mask=0;for(int i=0;i<B;i++)if(s&bit(ports[i]))mask|=1<<i;
                best[mask]=max(best[mask],t);
            }
        }
        for(int i=0;i<B;i++)for(int s=0;s<(1<<B);s++)
            if(s&(1<<i))best[s]=max(best[s],best[s^(1<<i)]);
        G patch(P);
        for(int i=0;i<L;i++)edge(patch,i,(i+1)%L);
        edge(patch,0,L);edge(patch,2,L+1);if(extra)edge(patch,L,L+1);
        vector<int> demand;
        for(int v=0;v<P;v++)for(int t=pc(patch[v]);t<3;t++)demand.push_back(v);
        if(int(demand.size())!=D)throw runtime_error("patch deficit");
        vector<pair<int,int>> tests;
        for(int s=1;s<(1<<P);s++){
            int t=pc(s);if(t<3)continue;
            bool ok=true;for(U z=s;z;z&=z-1)if(patch[lo(z)]&s){ok=false;break;}
            if(ok)tests.push_back({s,12-t});
        }
        do{
            bool ok=true;
            for(int i=1;i<D;i++)
                if(demand[i]==demand[i-1]&&slots[i]<=slots[i-1]){ok=false;break;}
            if(!ok)continue;assign[extra]++;
            array<U,7> adj{};array<int,7> portmask{};
            for(int i=0;i<D;i++){
                adj[demand[i]]|=bit(slots[i]);
                portmask[demand[i]]|=1<<pos[slots[i]];
            }
            for(int i=0;i<P&&ok;i++){
                if(pc(adj[i])==2){
                    int x=lo(adj[i]),y=lo(adj[i]&(adj[i]-1));
                    if((h[x]&bit(y)) || (L==5&&(h[x]&h[y])))ok=false;
                }
                for(int j=0;j<i&&ok;j++){
                    if((patch[i]&bit(j)) && (adj[i]&adj[j]))ok=false;
                    if(L==5 && (adj[i]&adj[j]) && (patch[i]&patch[j]))ok=false;
                    if(L==5 && pc(adj[i]&adj[j])>=2)ok=false;
                    if(L==5 && (patch[i]&bit(j)))
                        for(U z=adj[i];z;z&=z-1)if(h[lo(z)]&adj[j])ok=false;
                }
            }
            if(!ok)continue;simple[extra]++;
            for(auto [s,bound]:tests){
                int blocked=0;for(U z=s;z;z&=z-1)blocked|=portmask[lo(z)];
                if(best[((1<<B)-1)^blocked]>bound){ok=false;break;}
            }
            if(!ok)continue;tight[extra]++;
            G a=h;a.resize(32);
            for(int i=0;i<P;i++){
                for(U z=patch[i]&all(i);z;z&=z-1)edge(a,n+i,n+lo(z));
                for(U z=adj[i];z;z&=z-1)edge(a,n+i,lo(z));
            }
            if(comp(a,1)!=all(32))continue;
            for(int i=0;i<32;i++){
                if(pc(a[i])!=3)throw runtime_error("not cubic");
                for(U z=a[i];z;z&=z-1)if(a[i]&a[lo(z)])throw runtime_error("triangle");
            }
            if(L==5&&square(a))throw runtime_error("square");
            if(!seen.insert(canon(a)).second||!planar(a))continue;
            passed[extra]++;cout<<"G";for(U z:a)cout<<" "<<z;cout<<endl;
        }while(next_permutation(slots.begin(),slots.end()));
    }
    for(int e=0;e<2;e++)cout<<"L="<<L<<" xy="<<e<<" cores="<<counts[e]
        <<" attachments="<<assign[e]<<" girth_ok="<<simple[e]<<" alpha_ok="<<tight[e]
        <<" new_connected_planar_classes="<<passed[e]<<endl;
}
int main(int argc,char** argv){L=stoi(argv[1]);old=argv[2];run();}
'''
(work/"patch.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","patch.cpp","-o","patch"],cwd=work,check=True)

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
        b=p&-p
        if alpha(p)==alpha(p^b):
            yield from maximum(p^b)
        q=(p^b)&~a[b.bit_length()-1]
        if alpha(p)==1+alpha(q):
            for z in maximum(q):yield z|b
    assert alpha(F)==12
    mm=list(maximum(F))
    A=np.array([[(z>>v)&1 for z in mm] for v in range(32)],dtype=float)
    res=linprog(np.zeros(len(mm)),A_eq=A,b_eq=np.full(32,3/8),method="highs")
    if res.success:
        support=np.flatnonzero(res.x>1e-10)
        nums=[Fraction(float(res.x[i])).limit_denominator(10**7) for i in support]
        T=lcm(*(q.denominator for q in nums))
        mult=[int(q*T) for q in nums]
        if (min(mult)>0 and sum(mult)==T and
            all(8*sum(h for i,h in zip(support,mult) if mm[i]>>v&1)==3*T
                for v in range(32))):
            return ("exact uniform cover",T)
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
signal.setitimer(signal.ITIMER_REAL,273)
try:
    for L in (4,5):
        p=subprocess.Popen(["./patch",str(L),str(old)],cwd=work,text=True,
                           stdin=subprocess.PIPE,stdout=subprocess.PIPE,bufsize=1)
        queries=0
        results=Counter()
        try:
            with (work/f"cubic{L}.rows").open("w") as out:
                for line in p.stdout:
                    if line.startswith("?"):
                        a=tuple(map(int,line[1:].split()))
                        p.stdin.write("1\n" if nx.check_planarity(graph(a))[0] else "0\n")
                        p.stdin.flush()
                        queries+=1
                    elif line.startswith("G "):
                        a=tuple(map(int,line[1:].split()))
                        g=graph(a)
                        assert nx.is_connected(g) and nx.check_planarity(g)[0]
                        assert set(dict(g.degree()).values())=={3} and not any(nx.triangles(g).values())
                        out.write(line[2:]);out.flush()
                        results[test(a)]+=1
                    else:
                        print(line.rstrip(),flush=True)
            assert p.wait()==0
            print("COMPLETE shortest cycle",L,"kernel queries",queries,
                  "certificates",sorted(results.items()),flush=True)
        finally:
            if p.poll() is None:p.kill()
            p.wait()
except TimeoutError:
    print("Time slice ended during L =",L,"finished certificates",sorted(results.items()),
          "kernel queries",queries,flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
```
