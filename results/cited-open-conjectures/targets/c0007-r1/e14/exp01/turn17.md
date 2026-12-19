```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx

start=monotonic()
wings=sorted((int(x,16) for x in """
1eccc71fc0804068211c87cd018406200ff4139
1ecf9042488698260a1a124022d13cc490e11ed
1ecf904249309850c2189240239139c490e11cd
1ecf904249309850c2189240239139c490e11cf
1ecf904249309850c2189240639039c490e11cf
1ecf904286489810e4c5122021b13d4488e10dd
1ecf9042864898260a1c126021d13cc488e10ed
1ecf914249309850c2189240239139c490e11cd
1ecf944249309850c2189240239139c490e11cd
1f4c766025188c5843088940139299c250e09cd
1fbc2128525386218a80079c072500e0396a01f
1fc45c2246478c230a80071c072500e0396a41f
1fc45c2246478c230a80071c072500e0796a01f
""".split()),key=lambda h:(h.bit_count(),h))

# Independently enumerate the small triangle-free ordered graphs. A red pair
# in any 25-vertex candidate has one of these as its common-red graph.
# A fingerprint lookup is only a necessary condition: collisions never
# cause rejection. Apply it to EVERY red edge, not just marked anchors.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,25>;using U=uint64_t;
const int A=(1<<18)-1,ALL=(1<<25)-1;
int wt(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool clique(const Row& B,int s,int k){
    if(k==0)return true;
    while(wt(s)>=k){int b=lo(s);s^=b;if(clique(B,s&B[ix(b)],k-1))return true;}return false;
}
U fingerprint(const Row& B,int s){
    U a[25];int d[25]{},n=0;
    for(int q=s;q;q^=lo(q))d[ix(q)]=wt(B[ix(q)]&s);
    for(int q=s;q;q^=lo(q)){
        int v=ix(q);U h=0;
        // A commutative multiset hash; unsigned overflow is intentional.
        for(int p=s&B[v];p;p^=lo(p)){
            U w=d[ix(p)]+1;w*=0x9e3779b97f4a7c15ULL;h+=w^(w>>(d[ix(p)]+1));
        }
        a[n++]=h*67+d[v];
    }
    sort(a,a+n);U h=n;
    for(int i=0;i<n;i++)h=h*0x9e3779b185ebca87ULL+a[i];
    return h;
}
Row sm{};unordered_set<U> cat[19];long long ns[13]{};
void smdfs(int,int,int);
void smext(int n,int d,int f,int red,int rem){
    int S=((1<<n)-1)^red;
    if(!((S&(S-1))&f)){
        sm[n]=S;for(int z=S;z;z^=lo(z))sm[ix(z)]|=1<<n;
        int x=S&d;int h=f|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0);
        smdfs(n+1,d|S,h);
        for(int z=S;z;z^=lo(z))sm[ix(z)]^=1<<n;sm[n]=0;
    }
    while(rem){int b=lo(rem);rem^=b;smext(n,d,f,red|b,rem&sm[ix(b)]);}
}
void smdfs(int n,int d,int f){
    ns[n]++;
    if(n>=10)cat[n].insert(fingerprint(sm,(1<<n)-1));
    if(n<12)smext(n,d,f,0,(1<<n)-1);
}
struct Core{
    Row B{};int e,def=0;
    vector<int> T[4],dist[4],dom[9];
    vector<array<int,18>> aut;
    void init(){
        int n=A+1;vector<int> alpha(n),ne(n),slack(n);
        for(int v=0;v<18;v++)if(wt(B[v])==5)def|=1<<v;
        for(int m=0;m<n;m++){
            if(m){int v=ix(m),p=m^lo(m);alpha[m]=max(alpha[p],1+alpha[p&~B[v]]);ne[m]=ne[p]+wt(p&B[v]);}
            int j=wt(m)+1,cap=j<5?j*(j-1)/2:4*j-10;
            slack[m]=cap-ne[m]-wt(m);
        }
        // min_S (cap(|S|+1)-e(S)-|S intersect M|), simultaneously
        // for every M, by two Boolean-lattice distance transforms.
        auto transform=[&](vector<int>& f){
            for(int b=1;b<n;b*=2)for(int m=0;m<n;m++)if(m&b)f[m]=min(f[m],f[m^b]);
            for(int b=1;b<n;b*=2)for(int m=0;m<n;m++)if(!(m&b))f[m]=min(f[m],1+f[m|b]);
        };
        transform(slack);
        for(int m=0;m<n;m++)if(wt(m)<=66-e&&slack[m]>=0&&!clique(B,m,5))dom[wt(m)].push_back(m);
        for(int r=1;r<=3;r++){
            dist[r].assign(n,30);
            for(int m=0;m<n;m++)if(alpha[A^m]<r){
                bool ok=true;for(int q=m;q;q^=lo(q))if(alpha[(A^m)|lo(q)]<r)ok=false;
                if(ok){dist[r][m]=0;T[r].push_back(m);}
            }
            transform(dist[r]);
        }
    }
};
struct Rule{int s,r;};
struct Stats{long long nodes=0,hit=0,mincut=0,degree=0,common=0,wing=0,priv=0,pass=0;};
struct Job{
    Core& c;int b,e,k[5],D[5]{},mask[5]{},old[5]{},gid;
    vector<Rule> Q;Stats st;
    long long limit=5000000;bool stopped=false;
    vector<int> dom[5];
    static int printed[2];
    Job(Core& a,int gid,int b,int e):c(a),b(b),e(e),gid(gid){}
    void init(){
        int t=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,t++)if(b>>t&1){D[i]|=1<<j;D[j]|=1<<i;}
        for(int s=1;s<32;s++)if(wt(s)>=2&&wt(s)<=4){
            bool ok=true;for(int q=s;q;q^=lo(q))if(D[ix(q)]&s)ok=false;
            if(ok)Q.push_back({s,5-wt(s)});
        }
        for(int i=0;i<5;i++){
            for(int j=0;j<i;j++)if(k[j]==k[i]&&!((D[i]^D[j])&~((1<<i)|(1<<j))))old[i]|=1<<j;
            for(int m:c.dom[k[i]]){
                bool keep=true;
                for(auto R:Q)if(R.s&(1<<i)){
                    int d=0;for(int q=R.s^(1<<i);q;q^=lo(q))d+=k[ix(q)];
                    if(c.dist[R.r][m]>d){keep=false;break;}
                }
                if(keep)dom[i].push_back(m);
            }
        }
    }
    void leaf(){
        st.hit++;
        for(int i=0;i<5;i++)for(int q=mask[i];q;q^=lo(q)){
            bool privateEdge=false;
            for(auto R:Q)if(R.s&(1<<i)){
                int m=mask[i]^lo(q);
                for(int p=R.s^(1<<i);p;p^=lo(p))m|=mask[ix(p)];
                if(c.dist[R.r][m]){privateEdge=true;break;}
            }
            if(!privateEdge)return;
        }
        st.mincut++;
        Row B=c.B,red{};edge(B,23,24);
        for(int i=0;i<5;i++){
            edge(B,18+i,23);edge(B,18+i,24);
            for(int j=0;j<i;j++)if(D[i]>>j&1)edge(B,18+i,18+j);
            for(int q=mask[i];q;q^=lo(q))edge(B,18+i,ix(q));
        }
        int six=0,ds=0;
        for(int i=0;i<25;i++){
            int d=wt(B[i]);if(d<6)return;ds+=d;if(d==6)six|=1<<i;
            red[i]=ALL^B[i]^(1<<i);
        }
        assert(ds==2*e&&!clique(red,ALL,5));
        for(int q=six;q;q^=lo(q))if(!(B[ix(q)]&six))return;
        if(clique(B,ALL,6))return;
        st.degree++;
        for(int i=0;i<25;i++)for(int q=red[i]&((1<<i)-1);q;q^=lo(q)){
            int S=red[i]&red[ix(q)],n=wt(S);
            if(n>12||(n>=10&&!cat[n].count(fingerprint(B,S))))return;
        }
        st.common++;
        for(int q=six;q;q^=lo(q)){
            int s=red[ix(q)],sum=0,mn=18;
            for(int p=s;p;p^=lo(p)){int d=wt(B[ix(p)]&s);mn=min(mn,d);sum+=d;}
            if(mn<5||sum<116||sum>2*(e-29))return;
            if(mn==5&&sum<=118&&!cat[18].count(fingerprint(B,s)))return;
        }
        st.wing++;
        for(int i=0;i<25;i++)for(int q=B[i]&((1<<i)-1);q;q^=lo(q))
            if(!clique(red,red[i]&red[ix(q)],3))return;
        st.priv++;
        // Any minimum-weight red K4 has weight >=26 in these strata.
        if(clique(red,six,4))return;
        for(int i=0;i<25;i++)if(wt(B[i])==7&&clique(red,red[i]&six,3))return;
        st.pass++;
        if(printed[e-89]++<32){
            cout<<"G "<<gid<<" "<<e;for(int z:B)cout<<" "<<z;cout<<"\n";
        }
    }
    void dfs(int assigned,int U,const vector<int>& stabilizer){
        if(++st.nodes>limit){stopped=true;return;}
        if(assigned==31){if(!(c.def&~U))leaf();return;}
        int best=-1,score=-1000000,un[32]{},need[32]{},rem=31^assigned;
        for(auto R:Q){
            for(int q=R.s;q;q^=lo(q)){
                int v=ix(q);if(assigned&lo(q))un[R.s]|=mask[v];else need[R.s]+=k[v];
            }
            if(c.dist[R.r][un[R.s]]>need[R.s])return;
        }
        for(int p=rem;p;p^=lo(p)){
            int v=ix(p);if(old[v]&rem)continue;
            int s=-12*k[v];
            for(auto R:Q)if(R.s&lo(p))s+=max(0,6-need[R.s]+c.dist[R.r][un[R.s]])*(1+wt(R.s&assigned));
            if(s>score){best=v;score=s;}
        }
        assert(best>=0);
        int lb=0;for(int q=old[best];q;q^=lo(q))lb=max(lb,mask[ix(q)]);
        const vector<int>* L=&dom[best];vector<int> small;
        for(auto R:Q)if((R.s&rem)==(1<<best)&&need[R.s]==c.dist[R.r][un[R.s]]){
            for(int t:c.T[R.r]){int m=t&~un[R.s];if(wt(m)==k[best])small.push_back(m);}
            sort(small.begin(),small.end());small.erase(unique(small.begin(),small.end()),small.end());
            L=&small;break;
        }
        for(int h:*L){
            if(h<lb||(L==&small&&!binary_search(dom[best].begin(),dom[best].end(),h)))continue;
            bool ok=true;
            for(auto R:Q)if(R.s&(1<<best))if(c.dist[R.r][un[R.s]|h]>need[R.s]-k[best]){ok=false;break;}
            if(!ok)continue;
            vector<int> next;
            for(int g:stabilizer){
                int v=0;for(int q=h;q;q^=lo(q))v|=1<<c.aut[g][ix(q)];
                if(v<h){ok=false;break;}if(v==h)next.push_back(g);
            }
            if(!ok)continue;
            mask[best]=h;dfs(assigned|(1<<best),U|h,next);if(stopped)return;
        }
    }
};
int Job::printed[2]{};
int main(){
    smdfs(0,0,0);assert(ns[12]==301&&ns[11]==288512&&ns[10]==3606865);
    cout<<"C "<<cat[10].size()<<" "<<cat[11].size()<<" "<<cat[12].size()<<endl;
    int n;cin>>n;vector<Core>A0(n);
    for(auto& c:A0){
        int na;cin>>c.e;for(int i=0;i<18;i++)cin>>c.B[i];cin>>na;c.aut.resize(na);
        for(auto& p:c.aut)for(int& z:p)cin>>z;c.init();cat[18].insert(fingerprint(c.B,A));
    }
    cin>>n;auto tm=chrono::steady_clock::now();
    for(int i=0;i<n;i++){
        int g,b,e;cin>>g>>b>>e;Job x(A0[g],g,b,e);for(int& h:x.k)cin>>h;x.init();
        vector<int> aut;for(int j=0;j<(int)A0[g].aut.size();j++)aut.push_back(j);
        if(all_of(begin(x.dom),end(x.dom),[](const auto& a){return !a.empty();}))x.dfs(0,0,aut);
        auto& s=x.st;
        cout<<"J "<<i<<" "<<x.stopped<<" "<<s.nodes<<" "<<s.hit<<" "<<s.mincut<<" "<<s.degree
            <<" "<<s.common<<" "<<s.wing<<" "<<s.priv<<" "<<s.pass<<"\n";
        if(chrono::duration<double>(chrono::steady_clock::now()-tm).count()>204)break;
    }
}
'''
E5=list(C(range(5),2))
shapes=[]
for G in nx.graph_atlas_g():
    if len(G)!=5 or not G.number_of_edges() or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    E=set(tuple(sorted(p)) for p in G.edges())
    if len(E)>7:
        continue  # the 19-edge seven-set cannot admit an order
    b=sum(1<<i for i,p in enumerate(E5) if p in E)
    aut=[p for p in permutations(range(5)) if all(((i,j) in E)==(tuple(sorted((p[i],p[j]))) in E) for i,j in E5)]
    Q=[(p,5-r) for r in (2,3,4) for p in C(range(5),r) if not E.intersection(C(p,2))]
    shapes.append((b,E,aut,Q))
@lru_cache(None)
def profiles(ea,b,budget,alpha):
    _,E,aut,Q=next(z for z in shapes if z[0]==b)
    lo=[max(0,4-sum(i in p for p in E)) for i in range(5)]
    hi=66-ea
    w=[0]*5
    def dfs(i,z):
        if i==5:
            v=tuple(w)
            if z==0 and all(sum(v[j] for j in p)>=alpha[r-1] for p,r in Q) and all(v<=tuple(v[j] for j in a) for a in aut):
                yield v
            return
        for t in range(max(lo[i],z-hi*(4-i)),min(hi,z-sum(lo[i+1:]))+1):
            w[i]=t
            yield from dfs(i+1,z-t)
    return list(dfs(0,budget-ea-11-len(E)))
data=[str(len(wings))]
jobs=[]
for g,h in enumerate(wings):
    G=nx.Graph()
    G.add_nodes_from(range(18))
    G.add_edges_from(p for i,p in enumerate(C(range(18),2)) if h>>i&1)
    B=[sum(1<<j for j in G[i]) for i in G]
    gm=nx.isomorphism.GraphMatcher(G,G)
    aut=[tuple(f[i] for i in range(18)) for f in gm.isomorphisms_iter() if any(i!=j for i,j in f.items())]
    data.append(" ".join(map(str,(h.bit_count(),*B,len(aut)))))
    data.extend(" ".join(map(str,p)) for p in aut)
    # Minimum triangle transversal is six for each catalogued A, and
    # max blue clique is five (recheck the needed lower bounds).
    assert max(map(len,nx.find_cliques(G)))==5
    tau=(18,13,6)  # 13 red-triangle-free vertices would contradict R(K3,AP6)=13
    for b,*_ in shapes:
        for e in (89,90):
            jobs.extend((g,b,e,*v) for v in profiles(h.bit_count(),b,e,tau))
jobs.sort(key=lambda t:(t[2],sum(t[3:]),t[0],t[1],t[3:]))
data.append(str(len(jobs)))
data.extend(" ".join(map(str,t)) for t in jobs)
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"twin")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    ans=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=247)
out=defaultdict(Counter)
G=defaultdict(set)
for line in ans.stdout.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="C":
        print("common-red catalogue: necessary distinct fingerprints for n=10,11,12:",z)
    elif tag=="G":
        g,e,*B=z
        h=sum(1<<k for k,(i,j) in enumerate(C(range(25),2)) if B[i]>>j&1)
        G[e].add(h)
    else:
        id,stop,*s=z
        c=out[jobs[id][2]]
        c["partial" if stop else "finished"]+=1
        c.update(dict(zip(("nodes","cuts","minimal cuts","degree and K6","common-red","wing","all-private","s>=26"),s)))
print("jobs requested",Counter(t[2] for t in jobs),"results",dict(out))
print("first unordered survivors after all necessary tests",
      {e:[hex(h) for h in sorted(L)[:6]] for e,L in G.items()},"elapsed",round(monotonic()-start,2))
```
