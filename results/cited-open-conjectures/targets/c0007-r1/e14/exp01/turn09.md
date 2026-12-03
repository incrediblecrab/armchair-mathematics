```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
E = list(C(range(12),2))
eid = {e:i+1 for i,e in enumerate(E)}
F = [[eid[a,b],eid[a,c],eid[b,c]] for a,b,c in C(range(12),3)]
F += [[-eid[a,f],-eid[b,f],-eid[b,e],-eid[c,e],-eid[c,d]] for a,b,c,d,e,f in C(range(12),6)]
cores = []
with Solver(name="g4",bootstrap_with=F) as g:
    while g.solve():
        m = g.get_model()[:66]
        cores.append(sum(1<<j for j,x in enumerate(m) if x>0))
        g.add_clause([-x for x in m])
cores.sort(key=lambda h:(h.bit_count(),h))
assert Counter(h.bit_count() for h in cores)=={37:30,38:271}

# First classify ALL possible blue-neighbourhoods of a degree-five
# vertex of an 18-vertex wing. No marked-position or minimality filter.
P5 = list(C(range(5),2))
pi = {p:i for i,p in enumerate(P5)}
covered = set()
wshapes = defaultdict(set)
for h in range(1,1024):
    if h in covered:
        continue
    orbit = {sum(1<<pi[tuple(sorted((p[i],p[j])))] for k,(i,j) in enumerate(P5) if h>>k&1)
             for p in permutations(range(5))}
    covered.update(orbit)
    if any(all(h>>pi[e]&1 for e in C(S,2)) for S in C(range(5),4)):
        continue
    edges = [p for k,p in enumerate(P5) if h>>k&1]
    tri = [S for S in C(range(5),3) if all(h>>pi[e]&1 for e in C(S,2))]
    for eT in (37,38):
        for w in product(range(43-eT),repeat=5):
            cost=eT+15-len(edges)+sum(w)
            if cost<=61 and all(w[i]+w[j]>=7 for i,j in edges) and all(sum(w[i] for i in S)>=12 for S in tri):
                wshapes[eT,cost].add(min(orbit))
print("possible red five-neighbourhood masks after exact integer weight screen",
      sorted((k,sorted(v)) for k,v in wshapes.items()),flush=True)
assert all(h in (1,3) for (e,c),H in wshapes.items() if c<=59 for h in H)

# With <=59 edges the only possible red graphs on the five neighbours
# are one edge and a two-leaf star. Enumerate all (not only minimal)
# completions of their exact red K4 blocker on T and solve each order.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,18>;
int pc[4096],low(int x){return x&-x;}
'''
src=src.replace('int pc[4096],low','int pc[4096]; int low')
src+=r'''
int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool step(int S,int D,int H,int& d,int& h){
    if((S&(S-1))&H)return false;
    int x=S&D;d=D|S;h=H|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0);return true;
}
struct Order{
    const Row &B;const int *gap;
    int seq[18]{},tw[6]{},nt=0,rem=0,old[18]{},nb[18]{},nb2[18]{},ord[18]{};
    Order(const Row& b,const int* g):B(b),gap(g){
        for(int v=12;v<18;v++){
            int closed=B[v]|(1<<v);
            if(closed==(B[12]|(1<<12)))tw[nt++]=v;
            else{
                rem|=1<<v;
                for(int j=13;j<v;j++)if(closed==(B[j]|(1<<j)))old[v]|=1<<j;
            }
        }
    }
    void toggle(int* a,int v,int p){for(int z=B[v];z;z^=low(z))a[ix(z)]^=1<<p;}
    bool merge(int p,int m,int t,int D,int H){
        if(p==m&&t==nt)return true;
        for(int mode=0;mode<2;mode++){
            if(mode==0?t==nt:p==m)continue;
            int v=mode==0?tw[t]:seq[p],d,h;
            if(!step(nb2[v],D,H,d,h))continue;
            ord[p+t]=v;toggle(nb2,v,p+t);
            bool ok=merge(p+(mode==1),m,t+(mode==0),d,h);
            toggle(nb2,v,p+t);if(ok)return true;
        }
        return false;
    }
    bool dfs(int p,int r,int n,int D,int H){
        if(p==12&&!r)return merge(0,n,0,0,0);
        int domain=p<12?1<<p:0;
        for(int z=r;z;z^=low(z)){
            int v=ix(z),a=gap[B[v]&4095]>>p;
            if(!a)return false;
            if((a&1)&&!(r&old[v]))domain|=1<<v;
        }
        for(int z=domain;z;z^=low(z)){
            int v=ix(z),d,h;
            if(!step(nb[v],D,H,d,h))continue;
            seq[n]=v;toggle(nb,v,n);
            bool ok=dfs(p+(v<12),r&~(1<<v),n+1,d,h);
            toggle(nb,v,n);if(ok)return true;
        }
        return false;
    }
};
using U=unsigned long long;
struct Core{
    Row T{};int id,e,cl[4096]{},gap[4096]{},r,w[5]{};
    vector<int> all,partners[4096];unordered_set<U> no;
    long long seen[2]{},blocked[2]{},yes[2]{};
    void init(){
        e=0;for(int z:T)e+=pc[z];e/=2;cl[0]=1;
        for(int z=1;z<4096;z++){int b=low(z);cl[z]=cl[z^b]&&!((z^b)&~T[ix(b)]);}
        bool bad[13][4096]{};
        int path[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int z=0;z<4096;z++)if(pc[z]==5){
            int v[5],n=0;for(int q=z;q;q^=low(q))v[n++]=ix(q);
            for(int j=0;j<=5;j++){
                int a[6],req=0;bool hit=true;
                for(int i=0;i<6;i++)a[i]=i==j?-1:v[i-(i>j)];
                for(auto& p:path){
                    int x=a[p[0]],y=a[p[1]];
                    if(min(x,y)<0)req|=1<<max(x,y);
                    else if(!(T[x]&(1<<y))){hit=false;break;}
                }
                if(hit)for(int g=j?v[j-1]+1:0;g<=(j==5?12:v[j]);g++)bad[g][req]=true;
            }
        }
        for(int g=0;g<=12;g++){
            for(int b=1;b<4096;b*=2)for(int z=0;z<4096;z++)if(z&b)bad[g][z]|=bad[g][z^b];
            for(int z=0;z<4096;z++)if(!bad[g][z])gap[z]|=1<<g;
        }
        for(int h=0;h<4096;h++)if(gap[h]){assert(pc[h]<=42-e);all.push_back(h);}
        sort(all.begin(),all.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
        for(int a:all)for(int b:all)if(cl[4095&~(a|b)])partners[a].push_back(b);
    }
    U key(){
        array<int,5> t;copy(w,w+5,t.begin());
        if(r==1)sort(t.begin(),t.begin()+2);else sort(t.begin()+1,t.begin()+r+1);
        sort(t.begin()+r+1,t.end());U k=r;
        for(int h:t)k=(k<<12)|h;return k;
    }
    void leaf(int cost){
        seen[cost-58]++;
        bool blocked=false;
        for(int i=0;i<5&&!blocked;i++)for(int z=w[i];z;z^=low(z)){
            w[i]^=low(z);blocked=no.count(key());w[i]^=low(z);if(blocked)break;
        }
        if(blocked){no.insert(key());this->blocked[cost-58]++;return;}
        Row B=T;
        for(int i=0;i<5;i++){
            edge(B,12,13+i);
            for(int j=0;j<i;j++)if(j||i>r)edge(B,13+i,13+j);
            for(int z=w[i];z;z^=low(z))edge(B,13+i,ix(z));
        }
        Order o(B,gap);
        if(!o.dfs(0,o.rem,0,0,0)){no.insert(key());return;}
        yes[cost-58]++;
        cout<<"Y "<<id<<" "<<cost<<" "<<r;
        for(int x:w)cout<<" "<<x;for(int v:o.ord)cout<<" "<<v;cout<<"\n";
    }
    void gen(int i,int need,int first,int cost){
        if(i==5){if(!need)leaf(cost);return;}
        const vector<int>& L=i<=r?partners[w[0]]:all;
        for(int k=first;k<(int)L.size();k++){
            int h=L[k],nleft=i<=r?r-i+1:5-i;
            if(pc[h]*nleft>need)break;
            if(r==1&&i==1&&h<w[0])continue;
            w[i]=h; gen(i+1,need-pc[h],i==r?0:k,cost);
        }
    }
    void run(){
        init();
        for(int c=58;c<=59;c++)for(r=1;r<=2;r++)for(int t:all){
            int need=c-e-15+r-pc[t];w[0]=t;
            if(partners[t].empty()||need<r*pc[partners[t][0]])continue;
            gen(1,need,0,c);
        }
        cout<<"S "<<e;for(int i=0;i<2;i++)cout<<" "<<seen[i]<<" "<<blocked[i]<<" "<<yes[i];cout<<"\n";
    }
};
int main(){
    for(int s=1;s<4096;s++)pc[s]=pc[s^low(s)]+1;
    for(int i=0;i<301;i++){Core g;g.id=i;for(int v=0;v<12;v++)cin>>g.T[v];g.run();}
}
'''
def rows(h,n):
    B=[0]*n
    for k,(i,j) in enumerate(C(range(n),2)):
        if h>>k&1:
            B[i]|=1<<j;B[j]|=1<<i
    return B

with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"allwings")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    data="\n".join(" ".join(map(str,rows(h,12))) for h in cores)+"\n"
    out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=185).stdout
stats=defaultdict(Counter)
good=[]
for line in out.splitlines():
    tag,*values=line.split()
    a=list(map(int,values))
    if tag=="S":
        for i in range(2):
            for j,name in enumerate(("considered","blocked","orderable")):
                stats[a[0],58+i][name]+=a[1+3*i+j]
    else:
        good.append((a[0],a[1],a[2],tuple(a[3:8]),tuple(a[8:])))
print("all wings, core size / total blue / orbit-reduced fixed-core results",dict(stats),flush=True)

# Identify isomorphism types, first preserving T and its degree-five root.
def graph(h,n):
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(p for i,p in enumerate(C(range(n),2)) if h>>i&1)
    return G
def perm(h,p):
    return sum(1<<p[i] for i in range(12) if h>>i&1)
Ts=[]
@lru_cache(None)
def coord(id):
    H=graph(cores[id],12)
    for k,(T,aut) in enumerate(Ts):
        gm=nx.isomorphism.GraphMatcher(H,T)
        if gm.is_isomorphic():
            return k,tuple(gm.mapping[i] for i in range(12))
    aut=[tuple(f[i] for i in range(12)) for f in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    Ts.append((H,aut))
    return len(Ts)-1,tuple(range(12))
@lru_cache(None)
def orbitcol(k,w):
    return tuple(perm(w,p) for p in Ts[k][1])
def canonical(id,r,w):
    k,p=coord(id)
    columns=[orbitcol(k,perm(x,p)) for x in w]
    def normalize(x):
        if r==1:
            return tuple(sorted(x[:2])+sorted(x[2:]))
        return (x[0],*sorted(x[1:r+1]),*sorted(x[r+1:]))
    return k,r,min(map(normalize,zip(*columns)))
rooted={}
for id,c,r,w,o in good:
    k=canonical(id,r,w)
    if k not in rooted:
        B=rows(cores[id],12)+[0]*6
        def add(i,j):
            B[i]|=1<<j;B[j]|=1<<i
        for i in range(5):
            add(12,13+i)
            for j in range(i):
                if j or i>r:
                    add(13+i,13+j)
            for j in range(12):
                if w[i]>>j&1:
                    add(j,13+i)
        mask=sum(1<<j for j,(a,b) in enumerate(C(range(18),2)) if B[o[a]]>>o[b]&1)
        assert mask.bit_count()==c
        BB=rows(mask,18)
        assert not any(all(not(BB[a]>>b&1) for a,b in C(S,2)) for S in C(range(18),4))
        assert not any(all(BB[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(u,e),(u,d)))
                       for a,b,u,d,e,f in C(range(18),6))
        rooted[k]=mask
unrooted=defaultdict(list)
library=[]
for h in sorted(rooted.values()):
    G=graph(h,18)
    key=tuple(sorted(dict(G.degree()).values()))
    if not any(nx.is_isomorphic(G,H) for H in unrooted[key]):
        library.append(h)
        unrooted[key].append(G)
print("rooted catalogue by edge count",Counter(h.bit_count() for h in rooted.values()),
      "unrooted catalogue",Counter(h.bit_count() for h in library),flush=True)
print("18-vertex ordered BLUE masks, lex pairs, LSB first",
      [hex(h) for h in library],flush=True)

# Restrict every anchor profile to the red neighbourhood of each degree-six
# anchor. The other three anchors are ANY red triangle, not necessarily
# contained in T. This compares exact support multiplicities, not degrees.
D=defaultdict(set)
for h in library:
    B=rows(h,18)
    for tri in C(range(18),3):
        if any(B[i]>>j&1 for i,j in C(tri,2)):
            continue
        for p in permutations(tri):
            z=tuple(sorted(sum(1<<i for i,v in enumerate(p) if B[v]>>x&1)
                           for x in range(18) if x not in p))
            assert 0 not in z
            D[z].add(h.bit_count())
A=range(4)
S=defaultdict(list)
for s in (26,27,28):
    for r in range(5,s-20):
        zs=[z for z in CW([u for u in range(1,16) if u.bit_count()>=2],r)
            if sum(u.bit_count()-1 for u in z)==s-21]
        for m in CW(range(5),4):
            if sum(m)!=21-r:
                continue
            maps=[[sum(1<<p[i] for i in A if h>>i&1) for h in range(16)]
                  for p in permutations(A) if tuple(m[i] for i in p)==m]
            for z in zs:
                d=tuple(m[i]+sum(h>>i&1 for h in z) for i in A)
                if min(d)<6 or any(2+m[i]+m[j]+z.count(1<<i|1<<j)>12 for i,j in C(A,2)):
                    continue
                if any(tuple(sorted(f[h] for h in z))<z for f in maps):
                    continue
                supp=tuple(1<<i for i in A for _ in range(m[i]))+z
                signature=[]
                for i in A:
                    if d[i]!=6:
                        continue
                    others=[j for j in A if j!=i]
                    key=tuple(sorted(sum(1<<k for k,j in enumerate(others) if h>>j&1)
                                     for h in supp if not(h>>i&1)))
                    signature.append(tuple(sorted(D[key])))
                S[s].append(tuple(signature))
for s,F in S.items():
    print("s",s,"profiles",len(F),"degree-six anchor incidences by available rooted-wing edge totals",
          sorted(Counter(v for sig in F for v in sig).items()),
          "profiles in which some degree-six anchor cannot have such a wing at <=59",
          sum(() in sig for sig in F))
print("elapsed",round(monotonic()-start,2))
```
