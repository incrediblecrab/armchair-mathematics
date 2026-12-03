```python
# A fillable locked core needs no Steiner vertices: first add the forced
# ears at locked corners as in the previous search. Every remaining bounded
# nontriangle has only unlocked corners and admits a missing chord. Indeed,
# if all its distinct vertices formed a clique, restricting the embedding
# to that clique (of size <=4) would confine the face to a triangle; a
# simple connected graph on >=3 vertices cannot have a two-edge face.
# Thus testing all same-order disks also screens cores filled at higher order.
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import subprocess, json

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_set>
#include <vector>
#include <chrono>
using namespace std;
using U=uint64_t;
const int MAXN=14,B=64;
struct G {
    uint16_t adj[MAXN]={};
    uint8_t deg[MAXN]={},nx[MAXN][MAXN]={},pr[MAXN][MAXN]={};
};
int pc(unsigned m){return __builtin_popcount(m);}
int first(unsigned m){return __builtin_ctz(m);}
void link(G&g,int a,int b){
    if(!(g.adj[a]&(1u<<b))){
        g.adj[a]|=1u<<b;g.adj[b]|=1u<<a;++g.deg[a];++g.deg[b];
    }
}
void unlink(G&g,int a,int b){
    g.adj[a]^=1u<<b;g.adj[b]^=1u<<a;--g.deg[a];--g.deg[b];
}
void turn(G&g,int a,int b,int c){g.nx[a][b]=c;g.pr[a][c]=b;}
void tri(G&g,int a,int b,int c){
    turn(g,a,b,c);turn(g,b,c,a);turn(g,c,a,b);
}
struct Key{
    U lo=0,hi=0;
    bool operator==(const Key&k)const{return lo==k.lo&&hi==k.hi;}
    bool operator<(const Key&k)const{return hi!=k.hi?hi<k.hi:lo<k.lo;}
};
U mix(U x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct Hash{size_t operator()(const Key&k)const{return mix(k.lo)^mix(k.hi+63);}};
Key rooted(const G&g,int n,int v,int w,bool rev){
    const auto& rot=rev?g.pr:g.nx;
    int id[MAXN],q[MAXN],parent[MAXN];
    fill(id,id+n,-1);q[0]=v;id[v]=0;parent[0]=w;
    int cnt=1;Key k;
    for(int j=0;j<n;j++){
        int a=q[j],b=parent[j];
        do{
            if(id[b]<0){id[b]=cnt;q[cnt]=b;parent[cnt++]=a;}
            else if(id[b]<j){
                int pos=j*(j-1)/2+id[b];
                (pos<64?k.lo:k.hi)|=U(1)<<(pos%64);
            }
            b=rot[a][b];
        }while(b!=parent[j]);
    }
    return k;
}
int signature(const G&g,int v,int w,bool rev){
    const auto& rot=rev?g.pr:g.nx;
    int s=0,b=w;
    do{s=(s<<4)|g.deg[b];b=rot[v][b];}while(b!=w);
    return s;
}
bool canonical(const G&g,int n,Key&k){
    int d=g.deg[n-1];
    if(*min_element(g.deg,g.deg+n)<d)return false;
    int threshold=1<<28;
    for(int s=g.adj[n-1];s;s&=s-1)for(bool r:{false,true})
        threshold=min(threshold,signature(g,n-1,first(s),r));
    struct Dart{int v,w;bool r;};
    Dart darts[2*5*MAXN];int nd=0;
    for(int v=0;v<n;v++)if(g.deg[v]==d)
        for(int s=g.adj[v];s;s&=s-1)for(bool r:{false,true}){
            int w=first(s),z=signature(g,v,w,r);
            if(z<threshold)return false;
            if(z==threshold)darts[nd++]={v,w,r};
        }
    k={~U(0),~U(0)};
    for(int j=0;j<nd;j++)
        k=min(k,rooted(g,n,darts[j].v,darts[j].w,darts[j].r));
    return true;
}
U rng=1404;
U rnd(){return mix(rng+=0x9e3779b97f4a7c15ULL);}
vector<U> good;
uint8_t colors[B*64][MAXN];
int stride;
void tables(int n){
    stride=1<<n;
    good.assign(B*stride,0);
    vector<array<U,4>> present(stride);
    for(int h=0;h<B;h++){
        U val[MAXN][4]={};
        for(int j=0;j<64;j++){
            U z=rnd();
            for(int i=0;i<n;i++){
                int c=(z>>(2*i))&3;
                val[i][c]|=U(1)<<j;colors[64*h+j][i]=c;
            }
        }
        for(int s=0;s<stride;s++){
            if(!s){present[0]={};good[h*stride]=~U(0);continue;}
            for(int c=0;c<4;c++)
                present[s][c]=present[s&(s-1)][c]|val[first(s)][c];
            auto [a,b,c,d]=present[s];
            U cross=(a|b)&(c|d);
            good[h*stride+s]=pc(s)<2?~U(0):pc(s)==2?
                (a&b)|(c&d)|cross:((a&b)&(c|d))|((a|b)&(c&d));
        }
    }
}
struct Stats{
    U sphere=0,disk=0,pair=0,triple=0,lut=0,dfs=0,nodes=0,checked=0;
};
bool verify(int n,int apex,const int*nb,const uint8_t*c){
    for(int v=0;v<n;v++)if(v!=apex){
        int seen=0;
        for(int s=nb[v];s;s&=s-1)seen|=1<<c[first(s)];
        if(pc(seen)<min(3,pc(nb[v])))return false;
    }
    return true;
}
struct Search{
    int n,apex,nb[MAXN],need[MAXN],order[MAXN],m[4]={};
    uint8_t c[MAXN]={};
    U nodes=0;
    bool go(int at,int free,int used){
        ++nodes;
        for(int v=0;v<n;v++)if(v!=apex){
            int left=pc(free&nb[v]);
            if(left>=need[v])continue;
            int k=0;
            for(int i=0;i<used;i++)k+=bool(m[i]&nb[v]);
            if(k+left<need[v])return false;
        }
        if(!free)return true;
        int v=order[at],b=1<<v;
        for(int i=0;i<min(used+1,4);i++){
            c[v]=i;m[i]|=b;
            if(go(at+1,free^b,max(used,i+1)))return true;
            m[i]^=b;
        }
        return false;
    }
    bool solve(int size,int a,const int*S){
        n=size;apex=a;
        int score[MAXN]={},t=0;
        for(int v=0;v<n;v++){
            nb[v]=S[v];need[v]=min(3,pc(nb[v]));
            if(v==a)continue;
            order[t++]=v;
            for(int s=nb[v];s;s&=s-1)
                score[first(s)]+=1000/(1+abs(pc(nb[v])-3)*3);
        }
        stable_sort(order,order+t,[&](int i,int j){return score[i]>score[j];});
        return go(0,((1<<n)-1)^(1<<a),0);
    }
};
void candidate(const G&g,int n,int a){
    int b=first(g.adj[a]),start=b;
    cout<<"CANDIDATE {\"outer\":[";
    do{cout<<b;b=g.nx[a][b];if(b!=start)cout<<",";}while(b!=start);
    cout<<"],\"bounded\":[";
    bool sep=false;
    for(int v=0;v<n;v++)if(v!=a)for(int s=g.adj[v];s;s&=s-1){
        int u=first(s),w=g.nx[v][u];
        if(v<u&&v<w&&u!=a&&w!=a){
            if(sep)cout<<",";
            cout<<"["<<v<<","<<u<<","<<w<<"]";sep=true;
        }
    }
    cout<<"]}"<<endl;
}
bool test(const G&g,int n,Stats&st){
    ++st.sphere;
    for(int a=0;a<n;a++){
        ++st.disk;int nb[MAXN],stars[MAXN],ns=0,high=0;
        for(int v=0;v<n;v++){
            nb[v]=g.adj[v]&~(1<<a);
            if(v==a)continue;
            stars[ns++]=nb[v];high+=(pc(nb[v])==4||pc(nb[v])==5);
        }
        st.pair+=high*(high-1)/2;
        st.triple+=high*(high-1)*(high-2)/6;
        int witness=-1;
        for(int h=0;h<B;h++){
            U m=~U(0);
            for(int i=0;i<ns&&m;i++)m&=good[h*stride+stars[i]];
            if(m){witness=64*h+__builtin_ctzll(m);break;}
        }
        if(witness>=0){
            ++st.lut;
            if((st.sphere&255)==1){
                if(!verify(n,a,nb,colors[witness]))abort();
                ++st.checked;
            }
        }else{
            Search z;
            if(!z.solve(n,a,nb)){candidate(g,n,a);return false;}
            if(!verify(n,a,nb,z.c))abort();
            ++st.checked;++st.dfs;st.nodes+=z.nodes;
        }
    }
    return true;
}
int main(){
    const int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
    G initial;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)link(initial,i,j);
    tri(initial,0,1,2);tri(initial,0,3,1);tri(initial,0,2,3);tri(initial,1,3,2);
    vector<G> old{initial};
    auto start=chrono::steady_clock::now();
    for(int n=5;n<=MAXN;n++){
        tables(n);
        unordered_set<Key,Hash> seen;seen.reserve(expected[n]*11/10);
        vector<G> next;
        if(n<MAXN)next.reserve(expected[n]);
        Stats st;
        for(const G&g:old)for(int a=0;a<n-1;a++)for(int s=g.adj[a];s;s&=s-1){
            int P[5]={a,first(s)};
            for(int d=3;d<=5;d++){
                P[d-1]=g.nx[a][P[d-2]];
                if(P[d-1]==P[1])break;
                if(d==3&&(a>P[1]||a>P[2]))continue;
                if(d==4&&a>P[2])continue;
                G child=g;
                for(int j=2;j<=d-2;j++)unlink(child,a,P[j]);
                for(int j=0;j<d;j++)link(child,P[j],n-1);
                for(int j=0;j<d;j++)tri(child,P[j],P[(j+1)%d],n-1);
                Key key;
                if(!canonical(child,n,key)||!seen.insert(key).second)continue;
                if(!test(child,n,st))return 0;
                if(n<MAXN)next.push_back(child);
            }
        }
        if(st.sphere!=unsigned(expected[n])||st.disk!=n*st.sphere)abort();
        old.swap(next);
        cout<<"disk_order "<<n-1<<" spheres "<<st.sphere<<" apex_placements "<<st.disk
            <<" target_pair_markings "<<st.pair<<" target_triple_markings "<<st.triple
            <<" common_all_star_witnesses_lut/backtrack "<<st.lut<<"/"<<st.dfs
            <<" dfs_nodes "<<st.nodes<<" independently_recounted_witnesses "<<st.checked
            <<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
def check_candidate(rec):
    import networkx as nx
    from collections import Counter
    from pysat.solvers import Glucose3
    F = [rec["outer"], *rec["bounded"]]
    darts = Counter((f[i-1], x) for f in F for i, x in enumerate(f))
    G = nx.Graph()
    G.add_edges_from(darts)
    assert all(x != y and c == darts[y,x] == 1 for (x,y),c in darts.items())
    assert nx.is_connected(G) and len(G)-G.number_of_edges()+len(F) == 2
    assert all(len(f) == len(set(f)) == 3 for f in F[1:])
    for v in G:
        rot = {f[i-1]: f[(i+1)%len(f)] for f in F for i,x in enumerate(f) if x==v}
        x = next(iter(G[v]))
        cycle = set()
        while x not in cycle:
            cycle.add(x)
            x = rot[x]
        assert cycle == set(G[v])
    L = [v for v in G if G.degree(v) in (2,3)]
    H = [v for v in G if G.degree(v) in (4,5)]
    var = lambda v,c: 1+4*v+c
    flag = lambda v: 4*(max(G)+1)+1+v
    with Glucose3() as sat:
        for v in G:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
            for C in combinations(range(4),min(3,G.degree(v))-1):
                sat.add_clause([-flag(v), *[var(w,c) for w in G[v] for c in range(4) if c not in C]])
        solve = lambda S: sat.solve(assumptions=[flag(v) for v in S])
        assert not solve(G)
        print("independent unrestricted final map count 0; outer then bounded", F, flush=True)
        markings = []
        for k in (2,3):
            for T in combinations(H,k):
                minima = []
                for j in range(len(L)+1):
                    for low in combinations(L,j):
                        W = set(low)
                        if any(M<=W for M in minima) or solve((*low,*T)):
                            continue
                        minima.append(W)
                        if all(solve((*low,*(w for w in T if w!=v))) for v in T):
                            markings.append((T,low))
        print("all inclusion-minimal coupled markings", markings, flush=True)

with TemporaryDirectory(prefix="coupled-fillable-") as tmp:
    path=Path(tmp)
    (path/"screen.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(path/"screen.cpp"),"-o",str(path/"screen")],check=True)
    with subprocess.Popen([str(path/"screen")],stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("CANDIDATE "):
                check_candidate(json.loads(line.split(" ",1)[1]))
        assert proc.wait()==0
```
