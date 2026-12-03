```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
deadline = start + 268
masks = sorted(map(lambda s:int(s,16), """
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
""".split()), key=lambda h:(h.bit_count(),h))
assert Counter(h.bit_count() for h in masks)=={58:1,59:12}

def rows(n,edges):
    B=[0]*n
    for i,j in edges:
        B[i]|=1<<j
        B[j]|=1<<i
    return B

# Replay the twin branch without combining two different groups of
# label symmetries: no automorphism of the 18-vertex side is used in
# the search. Return ALL remaining graphs, not just the first 32.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,25>;
using Sig=array<unsigned long long,13>;
const int A=(1<<18)-1,ALL=(1<<25)-1;
int wt(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(Row& B,int v,int w){B[v]|=1<<w;B[w]|=1<<v;}
bool clique(const Row& B,int s,int k){
    if(k==0)return true;
    while(wt(s)>=k){int b=lo(s);s^=b;if(clique(B,s&B[ix(b)],k-1))return true;}
    return false;
}
Sig signature(const Row& B,int s){
    Sig a{};int d[25]{},n=0;
    for(int q=s;q;q^=lo(q))d[ix(q)]=wt(B[ix(q)]&s);
    for(int q=s;q;q^=lo(q)){
        int v=ix(q);unsigned long long z=0;
        for(int p=s&B[v];p;p^=lo(p))z+=1ULL<<(4*d[ix(p)]);
        a[n++]=z*16+d[v];
    }
    sort(a.begin(),a.begin()+n);return a;
}
Row sm{};set<Sig> cats[13];int ns[13]{};
void smdfs(int,int,int);
void ext(int n,int d,int f,int red,int rem){
    int S=((1<<n)-1)^red;
    if(!((S&(S-1))&f)){
        sm[n]=S;for(int z=S;z;z^=lo(z))sm[ix(z)]|=1<<n;
        int x=S&d;smdfs(n+1,d|S,f|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0));
        for(int z=S;z;z^=lo(z))sm[ix(z)]^=1<<n;sm[n]=0;
    }
    while(rem){int b=lo(rem);rem^=b;ext(n,d,f,red|b,rem&sm[ix(b)]);}
}
void smdfs(int n,int d,int f){
    ns[n]++;if(n>=10)cats[n].insert(signature(sm,(1<<n)-1));
    if(n<12)ext(n,d,f,0,(1<<n)-1);
}
// Look for an induced k-set whose blue edge count exceeds 4k-10.
// A found set is an order-independent obstruction; a miss makes no claim.
bool dense(const Row& red,int rem,int sel,int k,int missing){
    if(!k)return true;
    if(missing<0)return false;
    while(wt(rem)>=k){
        int b=lo(rem);rem^=b;
        int cost=wt(red[ix(b)]&sel);
        if(cost<=missing&&dense(red,missing==cost?rem&~red[ix(b)]:rem,sel|b,k-1,missing-cost))return true;
    }
    return false;
}
struct Core{
    Row B{};int e,def=0;
    vector<int> T[4],dist[4],dom[9];
    void init(){
        int n=A+1;vector<int> alp(n),ne(n),slack(n);
        for(int i=0;i<18;i++)if(wt(B[i])==5)def|=1<<i;
        for(int s=0;s<n;s++){
            if(s){int v=ix(s),r=s^lo(s);alp[s]=max(alp[r],1+alp[r&~B[v]]);ne[s]=ne[r]+wt(B[v]&r);}
            int j=1+wt(s);slack[s]=(j<5?j*(j-1)/2:4*j-10)-ne[s]-wt(s);
        }
        for(int b=1;b<n;b*=2)for(int s=0;s<n;s++)if(s&b)slack[s]=min(slack[s],slack[s^b]);
        for(int b=1;b<n;b*=2)for(int s=0;s<n;s++)if(!(s&b))slack[s]=min(slack[s],1+slack[s|b]);
        for(int s=0;s<n;s++)if(wt(s)<=66-e&&slack[s]>=0&&!clique(B,s,5))dom[wt(s)].push_back(s);
        for(int r=1;r<=3;r++){
            auto& d=dist[r];d.resize(n);
            for(int s=A;s>=0;s--){
                if(alp[A^s]<r){
                    bool min=true;for(int q=s;q;q^=lo(q))if(alp[(A^s)|lo(q)]<r)min=false;
                    if(min)T[r].push_back(s);
                }else{
                    int v=20;for(int q=A^s;q;q^=lo(q))v=std::min(v,1+d[s|lo(q)]);d[s]=v;
                }
            }
        }
    }
};
struct Rule{int s,r;};
struct Job{
    const Core& c;int b,e,k[5],D[5]{},mask[5]{},pre[5]{};
    vector<Rule> Q;vector<int> dom[5];
    long long count[6]{};
    Job(const Core& c,int b,int e):c(c),b(b),e(e){}
    void init(){
        int j=0;for(int u=0;u<5;u++)for(int v=u+1;v<5;v++,j++)if(b>>j&1){D[u]|=1<<v;D[v]|=1<<u;}
        for(int s=1;s<32;s++)if(wt(s)>=2&&wt(s)<=4){
            bool ok=true;for(int q=s;q;q^=lo(q))if(D[ix(q)]&s)ok=false;
            if(ok)Q.push_back({s,5-wt(s)});
        }
        for(int i=0;i<5;i++){
            for(int j=0;j<i;j++)if(k[j]==k[i]&&!((D[i]^D[j])&~((1<<i)|(1<<j))))pre[i]|=1<<j;
            for(int m:c.dom[k[i]]){
                bool ok=true;
                for(auto R:Q)if(R.s&(1<<i)){
                    int d=0;for(int q=R.s^(1<<i);q;q^=lo(q))d+=k[ix(q)];
                    if(c.dist[R.r][m]>d){ok=false;break;}
                }
                if(ok)dom[i].push_back(m);
            }
        }
    }
    void leaf(){
        count[1]++;
        for(int i=0;i<5;i++)for(int q=mask[i];q;q^=lo(q)){
            bool priv=false;for(auto R:Q)if(R.s&(1<<i)){
                int m=mask[i]^lo(q);
                for(int p=R.s^(1<<i);p;p^=lo(p))m|=mask[ix(p)];
                if(c.dist[R.r][m]){priv=true;break;}
            }
            if(!priv)return;
        }
        count[2]++;
        Row B=c.B,R{};edge(B,23,24);
        for(int i=0;i<5;i++){
            edge(B,18+i,23);edge(B,18+i,24);
            for(int j=0;j<i;j++)if(D[i]>>j&1)edge(B,18+i,18+j);
            for(int q=mask[i];q;q^=lo(q))edge(B,18+i,ix(q));
        }
        int six=0,ds=0;
        for(int i=0;i<25;i++){
            int d=wt(B[i]);if(d<6)return;ds+=d;if(d==6)six|=1<<i;R[i]=ALL^B[i]^(1<<i);
        }
        assert(ds==2*e&&!clique(R,ALL,5));
        for(int q=six;q;q^=lo(q)){
            int v=ix(q);if(!(B[v]&six))return;
            int s=R[v],sum=0;for(int p=s;p;p^=lo(p))sum+=wt(B[ix(p)]&s);
            if(sum<116||sum>2*(e-29))return;
        }
        for(int i=0;i<25;i++)for(int q=B[i]&((1<<i)-1);q;q^=lo(q))
            if(!clique(R,R[i]&R[ix(q)],3))return;
        count[3]++;
        if(clique(R,six,4))return;
        for(int i=0;i<25;i++)if(wt(B[i])==7&&clique(R,R[i]&six,3))return;
        for(int i=0;i<25;i++)for(int q=R[i]&((1<<i)-1);q;q^=lo(q)){
            int s=R[i]&R[ix(q)],n=wt(s);
            if(n>12||(n>=10&&!cats[n].count(signature(B,s))))return;
        }
        count[4]++;
        for(int n=6;n<=10;n++)if(dense(R,ALL,0,n,n*(n-1)/2-(4*n-9)))return;
        count[5]++;
        cout<<"G "<<e;for(int h:B)cout<<" "<<h;cout<<"\n";
    }
    void dfs(int assigned,int U){
        count[0]++;
        if(assigned==31){if(!(c.def&~U))leaf();return;}
        int best=-1,score=-1000000,un[32]{},need[32]{},rem=31^assigned;
        for(auto R:Q){
            for(int q=R.s;q;q^=lo(q)){
                int v=ix(q);if(assigned&lo(q))un[R.s]|=mask[v];else need[R.s]+=k[v];
            }
            if(c.dist[R.r][un[R.s]]>need[R.s])return;
        }
        for(int q=rem;q;q^=lo(q)){
            int v=ix(q);if(pre[v]&rem)continue;
            int s=-12*k[v];
            for(auto R:Q)if(R.s&lo(q))s+=max(0,6-need[R.s]+c.dist[R.r][un[R.s]])*(1+wt(R.s&assigned));
            if(s>score){best=v;score=s;}
        }
        assert(best>=0);
        int lb=0;for(int q=pre[best];q;q^=lo(q))lb=max(lb,mask[ix(q)]);
        const vector<int>* L=&dom[best];vector<int> small;
        for(auto R:Q)if((R.s&rem)==(1<<best)&&need[R.s]==c.dist[R.r][un[R.s]]){
            for(int t:c.T[R.r]){int m=t&~un[R.s];if(wt(m)==k[best])small.push_back(m);}
            sort(small.begin(),small.end());small.erase(unique(small.begin(),small.end()),small.end());
            L=&small;break;
        }
        for(int h:*L){
            if(h<lb||(L==&small&&!binary_search(dom[best].begin(),dom[best].end(),h)))continue;
            bool ok=true;
            for(auto R:Q)if(R.s&(1<<best)&&c.dist[R.r][un[R.s]|h]>need[R.s]-k[best]){ok=false;break;}
            if(ok){mask[best]=h;dfs(assigned|(1<<best),U|h);}
        }
    }
};
int main(){
    smdfs(0,0,0);assert(ns[10]==3606865&&ns[11]==288512&&ns[12]==301);
    int n;cin>>n;
    for(int g=0;g<n;g++){
        Core c;cin>>c.e;for(int i=0;i<18;i++)cin>>c.B[i];c.init();
        int nj;cin>>nj;long long totals[2][6]{};
        while(nj--){
            int b,e;cin>>b>>e;Job x(c,b,e);for(int& z:x.k)cin>>z;x.init();
            if(all_of(begin(x.dom),end(x.dom),[](const auto& a){return !a.empty();}))x.dfs(0,0);
            for(int j=0;j<6;j++)totals[e-89][j]+=x.count[j];
        }
        for(int t=0;t<2;t++){cout<<"S "<<g<<" "<<89+t;for(auto v:totals[t])cout<<" "<<v;cout<<"\n";}
    }
}
'''
E5=list(C(range(5),2))
P25=list(C(range(25),2))
shapes=[]
for G in nx.graph_atlas_g():
    if len(G)!=5 or not 1<=G.number_of_edges()<=7 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    E={tuple(sorted(p)) for p in G.edges()}
    b=sum(1<<j for j,p in enumerate(E5) if p in E)
    aut=[p for p in permutations(range(5)) if all(((i,j) in E)==(tuple(sorted((p[i],p[j]))) in E) for i,j in E5)]
    Q=[(p,5-r) for r in (2,3,4) for p in C(range(5),r) if not E.intersection(C(p,2))]
    shapes.append((b,E,aut,Q))

from functools import lru_cache
@lru_cache(None)
def profiles(ea,budget):
    ans=[]
    for b,E,aut,Q in shapes:
        hi=66-ea
        low=[max(0,4-sum(i in p for p in E)) for i in range(5)]
        def gen(w,z):
            i=len(w)
            if i==5:
                if not z and all(sum(w[v] for v in p)>=(0,18,13,6)[r] for p,r in Q):
                    if all(w<=tuple(w[v] for v in p) for p in aut):
                        ans.append((b,budget,*w))
                return
            for t in range(max(low[i],z-hi*(4-i)),min(hi,z-sum(low[i+1:]))+1):
                gen(w+(t,),z-t)
        gen((),budget-ea-11-len(E))
    return ans
data=[str(len(masks))]
for h in masks:
    B=rows(18,[p for j,p in enumerate(C(range(18),2)) if h>>j&1])
    jobs=profiles(h.bit_count(),89)+profiles(h.bit_count(),90)
    data.append(" ".join(map(str,(h.bit_count(),*B,len(jobs)))))
    data.extend(" ".join(map(str,z)) for z in jobs)

with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"repeat")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    ans=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=155)
counts=defaultdict(Counter)
groups=defaultdict(list)
examples=Counter()
for line in ans.stdout.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="S":
        gid,e,*v=z
        counts[e].update(dict(enumerate(v)))
    else:
        e,*B=z
        G=nx.Graph()
        G.add_nodes_from(range(25))
        G.add_edges_from((i,j) for i,j in P25 if B[i]>>j&1)
        sig=tuple(sorted((len(G[v]),tuple(sorted(len(G[u]) for u in G[v]))) for v in G))
        for H,E in groups[sig]:
            if nx.is_isomorphic(G,H):
                break
        else:
            H=G
            E=frozenset(G.edges())
            groups[sig].append((H,E))
        examples[E]+=1
print("nodes, full cuts, private cut, globally private after degree tests, common-red+s filter, density(6..10)",
      {e:[v[i] for i in range(6)] for e,v in counts.items()},
      "unmarked isomorphism classes",Counter(map(len,examples)),"sec",round(monotonic()-start,1),flush=True)

# Exact unrestricted SAT on each representative. Proof replay uses a
# separate encoding (one clause per directed simple six-vertex path).
# Any uncompleted proof or unfinished order query remains unresolved.
def bounded(s,ass,t):
    t=min(t,deadline-monotonic())
    if t<=0:
        return None
    clock=Timer(t,s.interrupt)
    clock.daemon=True
    clock.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        clock.cancel()
        clock.join()
        s.clear_interrupt()

def tournament(n):
    T={p:i+1 for i,p in enumerate(C(range(n),2))}
    def lt(i,j):
        return T[i,j] if i<j else -T[j,i]
    F=[]
    for i,j,k in C(range(n),3):
        F.extend(([-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]))
    return T,lt,F

def direct(edges):
    V=sorted(set(x for p in edges for x in p))
    n=len(V)
    p={v:i for i,v in enumerate(V)}
    T,lt,F=tournament(n)
    B=[set() for i in V]
    for i,j in edges:
        B[p[i]].add(p[j]);B[p[j]].add(p[i])
    def extend(path):
        if len(path)==6:
            a,f,b,e,c,d=path
            F.append([-lt(i,j) for i,j in zip((a,b,c,d,e),(b,c,d,e,f))])
            return
        for v in B[path[-1]].difference(path):
            extend(path+(v,))
    for i in range(n):
        extend((i,))
    return F

def replay(edges):
    F=direct(edges)
    with Solver(name="g3",bootstrap_with=F,with_proof=True) as g:
        ans=bounded(g,[],5)
        if ans is not False:
            return False,0
        pr=g.get_proof() or []
    n=0
    with Solver(name="m22",bootstrap_with=F) as s:
        for line in pr+["0"]:
            if line.startswith("d"):
                continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            ok,_=s.propagate(assumptions=[-x for x in c])
            assert not ok
            s.add_clause(c);n+=1
            if not c:
                return True,n
    raise AssertionError("no contradiction")

def order(E):
    V=range(25)
    T,lt,F=tournament(25)
    top=len(T);D={};sel={}
    B=[set() for _ in V]
    for i,j in sorted(E):
        B[i].add(j);B[j].add(i)
        top+=1;sel[i,j]=top
        for a,b in ((i,j),(j,i)):
            for k in range(1,5):
                top+=1;D[a,b,k]=top
            u=D[a,b,1]
            F.extend(([-sel[i,j],-lt(a,b),u],[-u,sel[i,j]],[-u,lt(a,b)]))
    for j in V:
        for i in B[j]:
            u=D[i,j,1]
            for a in B[j]-{i}:
                for k in (2,4):
                    F.append([-D[a,j,k-1],-lt(a,i),-u,D[i,j,k]])
            for f in B[i]-{j}:
                F.extend(([-D[i,f,2],-lt(j,f),-u,D[i,j,3]],[-D[i,f,4],-lt(j,f),-u]))
    rev={v:p for p,v in sel.items()}
    with Solver(name="g4",bootstrap_with=F) as s:
        ans=bounded(s,list(rev),5)
        if ans is True:
            pos={x for x in s.get_model() if x>0}
            seq=sorted(V,key=lambda j:sum((T[i,j] in pos if i<j else T[j,i] not in pos) for i in V if i!=j))
            reds=sum(all(j not in B[i] for i,j in C(Q,2)) for Q in C(seq,5))
            aps=sum(f in B[a]&B[b] and e in B[b]&B[c] and d in B[c] for a,b,c,d,e,f in C(seq,6))
            assert reds==aps==0
            mask=sum(1<<k for k,(i,j) in enumerate(P25) if seq[j] not in B[seq[i]])
            print("WITNESS red mask",hex(mask),"reds/APs",reds,aps,flush=True)
            return "ordered",None,0
        if ans is None:
            return "unknown",None,0
        K={rev[x] for x in s.get_core()}
        for v in sorted(V,key=lambda v:sum(v in p for p in K)):
            H=[sel[p] for p in K if v not in p]
            if len(H)<len(K) and bounded(s,H,.10) is False:
                K={rev[x] for x in s.get_core()}
        ok,steps=replay(K)
        return ("replayed" if ok else "unreplayed"),frozenset(K),steps

obs=[]
out=Counter()
pending=[]
proofsteps=0
for E,mult in sorted(examples.items(),key=lambda z:(len(z[0]),-z[1])):
    if any(K<=E for K in obs):
        out[len(E),"contains replayed obstruction"]+=1
        continue
    if monotonic()>=deadline-2:
        status,K,steps="unprocessed",None,0
    else:
        status,K,steps=order(E)
    out[len(E),status]+=1
    proofsteps+=steps
    if status=="ordered":
        break
    if status=="replayed":
        obs.append(K)
    else:
        pending.append((len(E),hex(sum(1<<i for i,p in enumerate(P25) if p in E))))
print("unrestricted orders by budget and graph class",dict(out),"checked direct RUP steps",proofsteps,
      "unresolved",pending[:12],"total unresolved",len(pending),"sec",round(monotonic()-start,2))
```
