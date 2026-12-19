```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
import networkx as nx
import subprocess, time

# Count, not just decide, the two order-18 searches. A reduced 4-way
# decision diagram represents a set of assignments to the 13 unpinned
# vertices. Its root count includes the multiplicity of skipped variables.
work = Path(mkdtemp(prefix="pocket-count-"))
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
W mix(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Node{array<U,4> c; U v,n;};
struct Entry{W key;U val;};
struct DD{
    int L; vector<Node>d;vector<U> table;vector<Entry> memo;
    DD(int l):L(l),table(1<<20),memo(1<<18){reset();}
    void reset(){d.clear();d.push_back({{},(U)L,0});d.push_back({{},(U)L,1});
        fill(table.begin(),table.end(),0);fill(memo.begin(),memo.end(),Entry{});}
    U hash(U v,array<U,4> a){
        return mix((W(a[0])*1000003+a[1])*1000033
              ^(W(a[2])*1000211+a[3])*1000249^W(v)*0x9e3779b97f4a7c15ULL);}
    void grow(){table.assign(2*table.size(),0);
        for(U i=2;i<d.size();i++){U s=hash(d[i].v,d[i].c)&(table.size()-1);
            while(table[s]) s=(s+1)&(table.size()-1);table[s]=i;}}
    U node(U v,array<U,4> a){
        if(a[0]==a[1]&&a[0]==a[2]&&a[0]==a[3])return a[0];
        if(10*d.size()>7*table.size())grow();
        U s=hash(v,a)&(table.size()-1);
        while(U i=table[s]){if(d[i].v==v&&d[i].c==a)return i;s=(s+1)&(table.size()-1);}
        U n=0;for(U i:a)n+=d[i].n<<(2*(d[i].v-v-1));
        U id=d.size();d.push_back({a,v,n});table[s]=id;return id;
    }
    U both(U a,U b){
        if(a>b)swap(a,b);if(!a)return 0;if(a==1||a==b)return b;
        W k=(W(a)<<32)|b;U s=mix(k)&(memo.size()-1);
        if(memo[s].key==k)return memo[s].val;
        U v=min(d[a].v,d[b].v);array<U,4>c;
        for(int j=0;j<4;j++){U i=d[a].v==v?d[a].c[j]:a,h=d[b].v==v?d[b].c[j]:b;c[j]=both(i,h);}
        U z=node(v,c);memo[s]={k,z};return z;
    }
    U test(U scope,U seen,int need){
        if(pc(seen)>=need)return 1;if(pc(seen)+pc(scope)<need)return 0;
        U v=lo(scope);array<U,4>a;
        for(int j=0;j<4;j++)a[j]=test(scope&(scope-1),seen|(1u<<j),need);
        return node(v,a);
    }
    U count(U r){return d[r].n<<(2*d[r].v);}
};
struct Test{U scope,seen;int need;U face,untouched;};
int main(int argc,char**argv){
    int n,h,nf,np;if(scanf("%d%d%d%d",&n,&h,&nf,&np)!=4)return 1;
    vector<U> N(n),F(nf);for(auto &u:N)scanf("%u",&u);for(auto &u:F)scanf("%u",&u);
    vector<array<int,4>> paths(np);for(auto &p:paths)for(int &v:p)scanf("%d",&v);
    int nt;scanf("%d",&nt);vector<U>T(nt);for(U&t:T)scanf("%u",&t);
    int first=argc>1?atoi(argv[1]):0,last=argc>2?atoi(argv[2]):np;
    for(int j=first;j<min(last,np);j++){
        auto p=paths[j];U ports=0;for(int v:p)ports|=1u<<v;
        vector<int> free;for(int v=0;v<n;v++)if(!(ports>>v&1))free.push_back(v);
        int L=free.size(),K=1<<L;vector<U> fn,nn;
        auto proj=[&](U s){U r=0;for(int i=0;i<L;i++)if(s>>free[i]&1)r|=1u<<i;return r;};
        for(U f:F)fn.push_back(proj(f));for(int v:free)nn.push_back(proj(N[v]));
        vector<W> opt(K);vector<int> prev(K);
        for(int s=1;s<K;s++){
            U frontier=0;int cross=0;
            for(U f:fn)if(f&~s)frontier|=f&s;
            for(U f:nn)cross+=bool(f&s)&&bool(f&~s);
            int k=2*pc(frontier)+cross;
            W val=~W(0);for(U a=s;a;a&=a-1){int i=lo(a);if(opt[s^(1<<i)]<val){val=opt[s^(1<<i)];prev[s]=i;}}
            opt[s]=val+(1ULL<<min(52,k));}
        vector<int> ord(n,-1);int s=K-1;
        for(int i=L-1;i>=0;i--){int z=prev[s];ord[free[z]]=i;s^=1<<z;}
        array<array<int,4>,3> pats={{{0,1,0,1},{0,1,0,2},{0,1,2,1}}};
        vector<array<U,3>> counts(nt);
        for(int k=0;k<3;k++){
            vector<Test> cs;
            auto add=[&](U a,int need,U face,U unt){U seen=0,scope=0;
                for(int i=0;i<4;i++)if(a>>p[i]&1)seen|=1u<<pats[k][i];
                for(int v:free)if(a>>v&1)scope|=1u<<ord[v];
                if(pc(seen)<need)cs.push_back({scope,seen,need,face,unt});};
            for(U f:F)add(f,3,f,0);for(int v:free)add(N[v],min(3,pc(N[v])),0,1u<<v);
            sort(cs.begin(),cs.end(),[](Test a,Test b){
                return make_tuple(a.scope?lo(a.scope):100,-pc(a.scope),a.scope,a.face,a.untouched)>
                       make_tuple(b.scope?lo(b.scope):100,-pc(b.scope),b.scope,b.face,b.untouched);});
            DD dd(L);vector<U> roots;
            auto init=[&](){roots.clear();for(auto c:cs)roots.push_back(dd.test(c.scope,c.seen,c.need));};
            init();
            for(int i=0;i<nt;i++){U r=1,t=T[i];
                for(int u=0;u<(int)cs.size()&&r;u++){
                    auto c=cs[u];
                    if((c.face&&(t&c.face)==c.face)||(c.untouched&&!(t&c.untouched)))r=dd.both(r,roots[u]);}
                counts[i][k]=dd.count(r);
                if(dd.d.size()>1100000){dd.reset();init();}}
        }
        array<int,8>hist{};W sum=0;U mn=~U(0),mx=0;int arg=0;
        for(int i=0;i<nt;i++){auto a=counts[i];U c=12*a[0]+24*a[1]+24*a[2];
            hist[bool(a[0])+2*bool(a[1])+4*bool(a[2])]++;
            if(c<mn){mn=c;arg=i;}mx=max(mx,c);sum+=c;}
        printf("h%d j%d nt%d hist",h,j,nt);for(int x:hist)printf(" %d",x);
        printf(" min %u max %u sum %llu T %u pinned %u %u %u\n",mn,mx,(unsigned long long)sum,T[arg],
               counts[arg][0],counts[arg][1],counts[arg][2]);fflush(stdout);
    }
}
'''
(work/"count.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-o",str(work/"count"),str(work/"count.cpp")],check=True)
codes=[b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"]
jobs=[]
for z,code in enumerate(codes):
    G=nx.from_graph6_bytes(code)
    _,E=nx.check_planarity(G)
    seen=set()
    faces=[tuple(E.traverse_face(u,v,seen)) for u in G for v in E[u] if (u,v) not in seen]
    for h in G:
        rim=list(E.neighbors_cw_order(h))
        if len(rim)<6: continue
        V=sorted(set(G)-{h})
        def mask(vs): return sum(1<<V.index(v) for v in vs)
        F=[mask(f) for f in faces if h not in f]
        N=[mask(set(G[v])-{h}) for v in V]
        paths=[(rim+rim)[j:j+4] for j in range(len(rim)) if not G.has_edge(rim[j],rim[(j+3)%len(rim)])]
        T={0}
        for f in F:T.update([t|f for t in T])
        ts=sorted(T)
        data=[len(V),h,len(F),len(paths),*N,*F,*(V.index(v) for p in paths for v in p),len(ts),*ts]
        file=work/f"{z}-{h}.in"
        file.write_text(" ".join(map(str,data)))
        jobs.append((file,paths))
print("work",work,flush=True)
start=time.monotonic()
for file,paths in jobs:
    for j,path in enumerate(paths):
        secs=260-(time.monotonic()-start)
        if secs<2:break
        try:
            r=subprocess.run([str(work/"count"),str(j),str(j+1)],input=file.read_bytes(),
                             capture_output=True,check=True,timeout=secs)
        except subprocess.TimeoutExpired:break
        line=r.stdout.decode().strip()
        with (work/"results").open("a") as out: print(file.stem,path,line,file=out)
        print(file.stem,path,line,flush=True)
    else:continue
    print("time checkpoint",file.stem,j,flush=True);break
print("elapsed",round(time.monotonic()-start,1))
```
