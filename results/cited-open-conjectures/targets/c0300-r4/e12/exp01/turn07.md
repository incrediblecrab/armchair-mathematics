```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import signal
import subprocess
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

# Regenerate the noncubic targets and the smaller tight components. A
# componentwise uniform cover rules out the nine-mark obstruction even
# when the nine marks are distributed arbitrarily among components.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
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
    U c=b,t=b;
    while(t){int i=lo(t);t&=t-1;U z=a[i]&~c;c|=z;t|=z;}
    return c;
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
unordered_map<string,bool> plan;
bool planar(G a){
    U active=all(a.size()),todo=active;
    while(todo){
        int v=lo(todo);U b=bit(v);todo^=b;U ns=a[v];
        if(pc(ns)>2)continue;
        active^=b;todo|=ns;
        for(U t=ns;t;t&=t-1)a[lo(t)]&=~b;
        if(pc(ns)==2)edge(a,lo(ns),lo(ns&(ns-1)));
        a[v]=0;
    }
    while(active){
        U c=comp(a,active&-active);active^=c;if(pc(c)<=4)continue;
        string key=ref(a,{c});auto it=plan.find(key);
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
bool misses(U ns,const vector<U>& sets){
    for(U s:sets)if(!(ns&s))return true;
    return false;
}
map<pair<int,int>,vector<G>> memo;
const vector<G>& gen(int,int);
template<class Accept>
void augment(int n,int k,int d,Accept accept){
    int m=n-d-1;
    for(const G& a:gen(m,k-1)){
        array<int,32> deg{};U ports=0;int dem=0,room=0;
        for(int i=0;i<m;i++){
            deg[i]=pc(a[i]);dem+=max(0,d-deg[i]);room+=3-deg[i];
            if(deg[i]<3)ports|=bit(i);
        }
        if(dem>2*d || (d==3&&room!=6))continue;
        vector<U> opts,top,next;
        if(d<=1)opts.push_back(0);
        for(U t=ports;t;t&=t-1){
            int u=lo(t);if(d<=2)opts.push_back(bit(u));
            for(U s=(t&(t-1))&~a[u];s;s&=s-1)opts.push_back(bit(u)|bit(lo(s)));
        }
        if(d>=2)isets(a,all(m),0,k-1,top);
        if(d==3)isets(a,all(m),0,k-2,next);
        array<U,3> chosen{};
        auto rec=[&](auto&& self,int j,int first)->void{
            if(j==d){
                for(int v=0;v<m;v++)if(deg[v]<d)return;
                if(d==3 && misses(chosen[0]|chosen[1]|chosen[2],next))return;
                G b=a;b.resize(n);
                for(int i=0;i<d;i++){
                    int y=m+i;edge(b,y,n-1);
                    for(U t=chosen[i];t;t&=t-1)edge(b,y,lo(t));
                }
                auto score=[&](int v){int z=0;for(U t=b[v];t;t&=t-1)z+=pc(b[lo(t)]);return z;};
                int s=score(n-1);
                for(int v=0;v<n-1;v++)if(pc(b[v])==d && score(v)<s)return;
                accept(b);return;
            }
            for(int l=first;l<int(opts.size());l++){
                U t=opts[l];bool ok=true;
                for(U z=t;z;z&=z-1)if(deg[lo(z)]==3){ok=false;break;}
                if(!ok)continue;
                for(int i=0;i<j;i++)if(misses(t|chosen[i],top)){ok=false;break;}
                if(!ok)continue;
                chosen[j]=t;
                for(U z=t;z;z&=z-1)deg[lo(z)]++;
                self(self,j+1,l);
                for(U z=t;z;z&=z-1)deg[lo(z)]--;
            }
        };
        rec(rec,0,0);
    }
}
const vector<G>& gen(int n,int k){
    auto id=make_pair(n,k);if(memo.count(id))return memo.at(id);
    auto& out=memo[id];
    if(n==0&&k>=0){out.push_back({});return out;}
    if(n<=0||k<=0||3*n>8*k)return out;
    unordered_set<string> seen;
    for(int d=0;d<=min({2,k,n-1});d++)
        augment(n,k,d,[&](const G& b){
            if(planar(b)&&seen.insert(canon(b)).second)out.push_back(b);
        });
    return out;
}
void emit(char type,const G& g){
    cout<<type;for(U r:g)cout<<" "<<r;cout<<endl;
}
int main(){
    for(int n:{8,16,24,32}){
        int k=3*n/8;unordered_set<string> cubes;
        for(const G& g:gen(n,k)){
            if(comp(g,1)!=all(n))continue;
            emit('N',g);
            if(n!=32)continue;
            vector<int> ports;for(int v=0;v<n;v++)if(pc(g[v])<3)ports.push_back(v);
            if(ports.size()!=2)continue;
            int x=ports[0],y=ports[1];
            if(pc(g[x])!=2||pc(g[y])!=2||(g[x]&bit(y))||(g[x]&g[y]))continue;
            G b=g;edge(b,x,y);
            if(planar(b)&&cubes.insert(canon(b)).second)emit('E',b);
        }
        if(n<32)augment(n,k,3,[&](const G& b){
            if(comp(b,1)==all(n)&&planar(b)&&cubes.insert(canon(b)).second)emit('C',b);
        });
        cout<<"done "<<n<<endl;
    }
}
'''

def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((v,u) for v,row in enumerate(a) for u in range(v) if row>>u&1)
    return g

def check_cover(a, sets, mult):
    n=len(a)
    for I in sets:
        assert I.bit_count()==3*n//8
        assert not any(a[v]&I for v in range(n) if I>>v&1)
    T=sum(mult)
    assert min(mult)>0 and all(8*sum(h for h,I in zip(mult,sets) if I>>v&1)==3*T
                                for v in range(n))
    return T

def certify(a):
    n=len(a);F=(1<<n)-1;g=graph(a)
    assert nx.is_connected(g) and nx.check_planarity(g)[0] and max(dict(g.degree()).values())<=3
    assert not any(nx.triangles(g).values())
    @lru_cache(None)
    def alpha(p):
        if not p:return 0
        b=p&-p
        return max(alpha(p^b),1+alpha((p^b)&~a[b.bit_length()-1]))
    assert alpha(F)==3*n//8

    # Break color symmetry on an edge, then lex-sort the interchangeable
    # columns. Neither step assumes that eight colors suffice.
    root=max(g,key=g.degree.__getitem__)
    order=list(nx.bfs_tree(g,root))
    x=lambda v,c:1+8*v+c
    top=8*n
    with Solver(name="g4") as sol:
        for v in g:
            row=[x(v,c) for c in range(8)]
            for t in combinations(row,6):sol.add_clause(list(t))
            for t in combinations(row,4):sol.add_clause([-z for z in t])
        for u,v in g.edges():
            for c in range(8):sol.add_clause([-x(u,c),-x(v,c)])
        for c in range(8):
            sol.add_clause([x(order[0],c)*(1 if c<3 else -1)])
            sol.add_clause([x(order[1],c)*(1 if 3<=c<6 else -1)])
        for c in (0,1,3,4,6):
            top+=1;eq=top;sol.add_clause([eq])
            for v in order[2:]:
                top+=1;y,z=x(v,c),x(v,c+1)
                sol.add_clause([-eq,y,-z])
                sol.add_clause([-eq,y,z,top])
                sol.add_clause([-eq,-y,-z,top])
                eq=top
        sol.conf_budget(18000)
        if sol.solve_limited():
            model=set(sol.get_model())
            sets=[sum(1<<v for v in g if x(v,c) in model) for c in range(8)]
            return "cover",check_cover(a,sets,[1]*8)

    def maxsets(p):
        if not p:
            yield 0
            return
        b=p&-p;q=(p^b)&~a[b.bit_length()-1]
        if alpha(p)==alpha(p^b):yield from maxsets(p^b)
        if alpha(p)==1+alpha(q):
            for z in maxsets(q):yield z|b
    mm=list(maxsets(F))
    A=np.array([[(I>>v)&1 for I in mm] for v in g],dtype=float)
    res=linprog(np.zeros(len(mm)),A_eq=A,b_eq=np.full(n,3/8),method="highs")
    if res.success:
        ix=np.flatnonzero(res.x>1e-10)
        nums=[Fraction(float(res.x[i])).limit_denominator(10**8) for i in ix]
        T=lcm(*(q.denominator for q in nums));mult=[int(q*T) for q in nums]
        if all(8*sum(h for h,i in zip(mult,ix) if mm[i]>>v&1)==3*T for v in g):
            return "cover",check_cover(a,[mm[i] for i in ix],mult)
    if n<32:
        return "small cover not found",0
    with Solver(name="g4",bootstrap_with=CardEnc.equals(list(range(1,33)),9).clauses) as sol:
        while sol.solve():
            model=set(sol.get_model());S=sum(1<<v for v in g if v+1 in model)
            bad=max(mm,key=lambda I:(I&S).bit_count())
            if (bad&S).bit_count()<=3:
                @lru_cache(None)
                def mw(p):
                    if not p:return 0
                    b=p&-p
                    return max(mw(p^b),6+bool(S&b)+mw((p^b)&~a[b.bit_length()-1]))
                M=mw(F);assert 8*M<603
                print("SEPARATOR",sorted(g.edges()),"S",[v for v in g if S>>v&1],"M",M,flush=True)
                return "separator",M
            for t in combinations([v+1 for v in g if bad>>v&1],4):
                sol.add_clause([-z for z in t])
    return "no nine-set",0

def timeout(*args):raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
signal.setitimer(signal.ITIMER_REAL,284)
stats=Counter();done=[];queries=0
try:
    with TemporaryDirectory(prefix="uniform32_",dir=".") as name:
        work=Path(name).resolve()
        (work/"uniform.cpp").write_text(src)
        subprocess.run(["c++","-std=c++17","-O3","uniform.cpp","-o","uniform"],cwd=work,check=True)
        p=subprocess.Popen(["./uniform"],cwd=work,text=True,bufsize=1,
                           stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        try:
            for line in p.stdout:
                if line.startswith("?"):
                    a=tuple(map(int,line[1:].split()))
                    p.stdin.write("1\n" if nx.check_planarity(graph(a))[0] else "0\n")
                    p.stdin.flush();queries+=1
                elif line.startswith("done"):
                    n=int(line.split()[1]);done.append(n)
                    print("COMPLETE",n,sorted((k[1:],v) for k,v in stats.items() if k[0]==n),
                          "kernel queries",queries,flush=True)
                else:
                    typ=line[0];assert typ in "NCE"
                    a=tuple(map(int,line[1:].split()))
                    label,T=certify(a)
                    stats[len(a),typ,label,T]+=1
            assert p.wait()==0
        finally:
            if p.poll() is None:p.kill()
            p.wait()
except TimeoutError:
    print("Time slice ended; completed orders",done,"computed certificates",sorted(stats.items()),flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)

if all(n in done for n in (8,16,24)):
    counts={n:sum(h for (m,t,label,T),h in stats.items() if m==n and label=="cover")
            for n in (8,16,24)}
    assert counts=={8:1,16:6,24:16}
    c8,c16,c24=(counts[n] for n in (8,16,24))
    from math import comb
    print("Exactly covered disconnected tight classes by component orders:",
          {"8+24":c8*c24,"16+16":comb(c16+1,2),
           "8+8+16":comb(c8+1,2)*c16,"8+8+8+8":comb(c8+3,4)})
```
