```python
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
from pysat.solvers import Solver

V = ["".join(z) for z in combinations("12345", 2)]
P = nx.Graph()
P.add_nodes_from(V)
P.add_edges_from((u,v) for u,v in combinations(V,2) if set(u).isdisjoint(v))
K = P.subgraph(sorted(set(V)-{"12","34"})).copy()
order = sorted(K)
ports = ["35","45","15","25"]
D = dict(nx.all_pairs_shortest_path_length(K))
R = (1,1,2,3)
core = [x for x in product(range(4),repeat=8)
        if next((c for c in x if c < 2), 1) == 0
        and all(x[i]!=x[j] or D[order[i]][order[j]]>R[x[i]]
                for i,j in combinations(range(8),2))]
assert len(core)==54
rows = [[min([R[c]]+[D[p][v] for i,v in enumerate(order) if x[i]==c])
         for p in ports for c in range(4)] for x in core]
perms = [(0,1,2,3),(0,2,1,3),(0,3,1,2)]

def intact(G, corelabels):
    nodes = list(G)
    d = dict(nx.all_pairs_shortest_path_length(G))
    lit = {(v,c):1+4*i+c for i,v in enumerate(nodes) for c in range(4)}
    clauses = []
    for v in nodes:
        clauses.append([lit[v,c] for c in range(4)])
        clauses.extend([-lit[v,a],-lit[v,b]] for a,b in combinations(range(4),2))
    for u,v in combinations(nodes,2):
        clauses.extend([-lit[u,c],-lit[v,c]] for c in range(4) if d[u][v]<=R[c])
    mask = 0
    witness = None
    with Solver(name="g3",bootstrap_with=clauses) as s:
        for i,x in enumerate(core):
            if s.solve(assumptions=[lit[v,c] for v,c in zip(corelabels,x)]):
                mask |= 1<<i
                if witness is None:
                    model = set(s.get_model())
                    witness = {v:next(c for c in range(4) if lit[v,c] in model) for v in nodes}
                    assert all(witness[u]!=witness[v] or d[u][v]>R[witness[u]]
                               for u,v in combinations(nodes,2))
    return mask,witness

assert intact(P, order)[0]==0
print("Intact restoration: 0/108. Core order",order,"ports",ports,flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using H=uint64_t;
int pc(U t){return __builtin_popcount(t);}
int hc(H t){return __builtin_popcountll(t);}
int lo(U t){return __builtin_ctz(t);}
int n;
using A=array<U,16>;
U nb(const A&a,U t){U r=0;while(t){r|=a[lo(t)];t&=t-1;}return r;}
bool connected(const A&a){U t=1;for(;;){U y=t|nb(a,t);if(t==y)return pc(t)==n;t=y;}}
H mix(H a,H b){return (a^b)*1099511628211ULL;}
struct G{
    A a{};array<H,16>s{};array<int,16>o{};
    void edge(int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;}
    H key(){
        for(int i=0;i<n;i++){
            H h=17;U seen=0,f=1u<<i;
            while(f){seen|=f;U z=0;int e=0;
                for(U t=f;t;t&=t-1){U b=a[lo(t)];e+=pc(b&f);z|=b;}
                h=mix(h,pc(f)*64+e);f=z&~seen;
            }s[i]=h;
        }
        auto p=s;
        for(int i=0;i<n;i++){array<H,3> q;int j=0;
            for(U t=a[i];t;t&=t-1)q[j++]=p[lo(t)];
            assert(j==3);sort(q.begin(),q.end());for(H b:q)s[i]=mix(s[i],b);
        }
        p=s;sort(p.begin(),p.begin()+n);H h=37;for(int i=0;i<n;i++)h=mix(h,p[i]);return h;
    }
    void ordering(){
        int f[16]={};for(int i=0;i<n;i++)for(int j=0;j<n;j++)f[i]+=s[i]==s[j];
        U seen=0;for(int k=0;k<n;k++){int b=-1,z=-1000;
            for(int i=0;i<n;i++)if(!(seen>>i&1)){int v=32*pc(a[i]&seen)-f[i];if(v>z)z=v,b=i;}
            o[k]=b;seen|=1u<<b;
        }
    }
    bool rec(const G&g,int k,U used,A&d,U prev)const{
        if(k==n)return true;int i=o[k];U save=d[i],v=save&~used;
        for(U t=a[i]&prev;t;t&=t-1)v&=g.a[lo(d[lo(t)])];
        while(v){U b=v&-v;v-=b;d[i]=b;if(rec(g,k+1,used|b,d,prev|(1u<<i)))return true;}
        d[i]=save;return false;
    }
    bool iso(const G&g)const{
        A d{};for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(s[i]==g.s[j])d[i]|=1u<<j;
            if(!d[i])return false;}return rec(g,0,0,d,0);
    }
};
using Edge=pair<int,int>;
vector<Edge> edges(const A&a,int size){
    vector<Edge> e;for(int i=0;i<size;i++)for(int j=i+1;j<size;j++)if(a[i]>>j&1)e.emplace_back(i,j);return e;
}
vector<G> generate(const vector<G>&old){
    vector<G> gs;unordered_map<H,vector<int>> bins;
    auto add=[&](G&g){auto&v=bins[g.key()];for(int i:v)if(gs[i].iso(g))return;
        g.ordering();v.push_back(gs.size());gs.push_back(g);};
    if(n%4==0){G g;for(int s=0;s<n;s+=4)for(int i=s;i<s+4;i++)for(int j=i+1;j<s+4;j++)g.edge(i,j);add(g);}
    for(G g:old){auto e=edges(g.a,n-2);int x=n-2,y=n-1;
        for(auto [i,j]:e)for(auto [k,l]:e)if(i<k&&j!=k&&j!=l){
            g.edge(i,j);g.edge(k,l);g.edge(x,y);int p[]={i,j,k,l};
            for(int h=1;h<=3;h++){
                auto flip=[&](){for(int b=0;b<4;b++)g.edge(p[b],b==0||b==h?x:y);};
                flip();add(g);flip();
            }g.edge(i,j);g.edge(k,l);g.edge(x,y);
        }
    }return gs;
}
struct T{H x[3]{};};
constexpr H ALL=(H(1)<<54)-1;
const int perm[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}},r[4]={1,1,2,3};
T lookup[256][4],initial[64];
void prep(){
    for(int h=0;h<54;h++){int p[4][4];for(auto&j:p)for(int&c:j)cin>>c;assert(cin);
        for(int m=0;m<3;m++){H b=H(1)<<h;
            for(int s=0;s<256;s++)for(int c=0;c<4;c++){
                bool ok=true;for(int j=0;j<4;j++)if(((s>>(2*perm[m][j]))&3)+1+p[j][c]<=r[c])ok=false;
                if(ok)lookup[s][c].x[m]|=b;
            }
            int bad=0;
            for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(!p[i][3]&&!p[j][3]){
                int a=perm[m][i],d=perm[m][j];if(a>d)swap(a,d);
                int ix=0;for(int u=0;u<4;u++)for(int v=u+1;v<4;v++,ix++)if(a==u&&d==v)bad|=1<<ix;
            }
            for(int s=0;s<64;s++)if(!(s&bad))initial[s].x[m]|=b;
        }
    }
}
U ball[16][4],ports;
const T* row[16];T found,want;int cutoff;
void dfs(U rem,U d0,U d1,U d2,U d3,T t){
    for(int m=0;m<3;m++)t.x[m]&=want.x[m];
    if(!(t.x[0]|t.x[1]|t.x[2]))return;
    if(!rem){
        for(int m=0;m<3;m++)if(t.x[m]){found.x[m]|=t.x[m];
            want.x[m]=hc(found.x[m])>cutoff?0:(ALL&~found.x[m]);}
        return;
    }
    U a=d0|d1,b=d2|d3;if(rem&~(a|b))return;
    U e=d0&d1,f=d2&d3,cand=rem&~(e|f|(a&b));
    if(!cand)cand=rem&~((e&b)|(f&a));
    if(!cand)cand=rem&~(e&f);
    if(!cand)cand=rem;
    if(cand&ports)cand&=ports;
    int v=lo(cand);U bit=1u<<v;rem^=bit;
    for(int c=0;c<4;c++){
        if(!((c==0?d0:c==1?d1:c==2?d2:d3)&bit))continue;
        T u;for(int m=0;m<3;m++)u.x[m]=t.x[m]&row[v][c].x[m];
        U keep=~ball[v][c];
        dfs(rem,c==0?d0&keep:d0,c==1?d1&keep:d1,c==2?d2&keep:d2,c==3?d3&keep:d3,u);
        if(!(want.x[0]|want.x[1]|want.x[2]))return;
    }
}
using Clock=chrono::steady_clock;
int main(){
    prep();auto start=Clock::now();
    auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    int known[]={1,2,5,19,85,509,4060};
    vector<G> gs;
    for(n=4;n<=16;n+=2){
        gs=generate(gs);int num=0;
        for(const auto&g:gs)num+=connected(g.a);
        assert(num==known[(n-4)/2]);int ix=0,best=55,wm=-1;array<int,4>wp{};A wa{};
        H witness=0;long long cuts=0,skip=0,ties=0,hist[55]={};
        bool full=n<=10;U all=(1u<<n)-1;
        for(const auto&g:gs)if(connected(g.a)){
            A a=g.a;auto E=edges(a,n);
            for(auto [i,j]:E)for(auto [k,l]:E)if(i<k&&j!=k&&j!=l){
                auto flip=[&](){a[i]^=1u<<j;a[j]^=1u<<i;a[k]^=1u<<l;a[l]^=1u<<k;};
                flip();if(!connected(a)){++skip;flip();continue;}++cuts;
                array<int,4> p={i,j,k,l};ports=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);
                for(int v=0;v<n;v++){
                    U t=a[v]|(1u<<v);ball[v][0]=ball[v][1]=t;
                    t|=nb(a,t);ball[v][2]=t;ball[v][3]=t|nb(a,t);int s=0;
                    for(int z=0;z<4;z++){
                        int d=v==p[z]?0:(a[v]>>p[z]&1)?1:(t>>p[z]&1)?2:3;s|=d<<(2*z);
                    }row[v]=lookup[s];
                }
                int s=0,z=0;for(int u=0;u<4;u++)for(int v=u+1;v<4;v++,z++)s|=((a[p[u]]>>p[v])&1)<<z;
                found=T{};want=T{{ALL,ALL,ALL}};cutoff=full?54:best;
                dfs(all,all,all,all,all,initial[s]);
                for(int m=0;m<3;m++){int val=hc(found.x[m]);if(full)hist[val]++;
                    if(val<best){best=val;ties=0;wm=-1;}
                    if(val==best){++ties;if(wm<0){wm=m;wp=p;wa=g.a;witness=found.x[m];}}
                }flip();
            }
            ++ix;if(sec()>247)break;
        }
        cout<<"ORDER "<<n<<" bases "<<ix<<"/"<<num<<" connected_cuts "<<cuts<<" disconnected "<<skip
            <<" matching_reps "<<3*cuts<<" min_labelled "<<2*best<<" ties "<<ties<<" elapsed "<<sec()<<endl;
        if(full){cout<<"HIST";for(int z=0;z<=54;z++)if(hist[z])cout<<" "<<2*z<<":"<<hist[z];cout<<endl;}
        cout<<"WIN "<<n<<" "<<best<<" "<<wm<<" "<<witness;
        for(int z:wp)cout<<" "<<z;for(int i=0;i<n;i++)cout<<" "<<wa[i];cout<<endl;
        if(sec()>247)break;
    }
}
'''
with TemporaryDirectory(prefix="capscan_") as tmp:
    w = Path(tmp)
    (w/"scan.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","scan.cpp","-o","scan"],cwd=w,check=True)
    data = "\n".join(" ".join(map(str,row)) for row in rows)+"\n"
    out = subprocess.run(["./scan"],cwd=w,input=data,text=True,stdout=subprocess.PIPE,timeout=265,check=True).stdout
print(out,flush=True)
for line in out.splitlines():
    if not line.startswith("WIN "):
        continue
    n,best,m,mask,*rest = map(int,line.split()[1:])
    p,adj = rest[:4],rest[4:]
    E = [(i,j) for i,j in combinations(range(n),2) if adj[i]>>j&1]
    J = nx.Graph()
    J.add_nodes_from(range(n+8))
    J.add_edges_from(E)
    J.remove_edges_from([p[:2],p[2:]])
    J.add_edges_from((n+order.index(u),n+order.index(v)) for u,v in K.edges())
    seam = [(n+order.index(u),p[j]) for u,j in zip(ports,perms[m])]
    J.add_edges_from(seam)
    assert nx.is_connected(J) and all(d==3 for _,d in J.degree())
    sm,witness = intact(J, range(n,n+8))
    assert sm==mask and sm.bit_count()==best
    print("SAT-checked minimizer: n =",n,"base edges",E,"cut",p[:2],p[2:],
          "seams",seam,"surviving labelled",2*best,
          "colouring",None if witness is None else "".join(str(witness[v]) for v in range(n+8)),flush=True)
```

