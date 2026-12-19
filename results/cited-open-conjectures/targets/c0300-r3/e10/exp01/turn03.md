```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import base64, ctypes as ct, shutil, subprocess, tempfile, time, zlib
import networkx as nx

archive = 'c-pm=TZ`L3429qGr;b!*(WYscfGK$#FBBZuLLdA0E6JB!)|at2JLF<3XFi{i<Z<**O{v+Xi|FwMiHL0wp-TL=OYtM1$a_`@DB<uidWz@|i(WvmX!hvqV-(F@)Cli@5t4KHusfRv6*BH$%19<onHg%|_F}&tdk~f38s436d_cK%2Ok=*3g*r)jlI1O4|)i#($DZ|9bcyTGRu#wNs3%*ZnHM$zs>ShUl-}oB)I<yRAE`Kx#g!q|GnP%3;HfUoxab%hK0~)r8xNw9{7HqYwth}z2H`lPCxj$V9-Zzmg)DSdcjA%`<Gfu_<8969Lvf$!fpf#P0COO`;jHWG#qa~_E?<Q3~kSB<yQ6vy331A?4NaCRCFV^f(UxW!luu)(L6xMI{gXIDW~cAPHl>8hJG@qr?1HAX=P4rK79pr+NsV$r*c|UDB4yi*|7ZK@%I3w>o)n!>X$5Ew%w*_o71tU)|Q<5R{7pS^Ic2fe))Y)W47Q5<+x;oUq_(W2z|SO%60jC_fY!25}L12zRT$(lvhFN1}g32B%tTj%g^+f)7B{|FgX1=0_8HNV=YB}p>nxX@B%dcZQwv_mOlm^Z>hoQuO~uX8=vO%xT5-9pVl><{}nX9lt8Pco!`berUz8<t;i{_f$}^weWInfyPDS~j{99oT*0xQ>e`mt29;T;6hi+4LQ=2H'
work = Path(tempfile.mkdtemp(prefix="claw-native-", dir=".")).resolve()
print("Work:", work, flush=True)
data = zlib.decompress(base64.b85decode(archive))
(work/"cores.g6").write_bytes(data)

screen_src = r'''
def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip()

def unions(C,n,lo=8):
    if not n:
        yield ()
    for s in range(lo,n+1,8):
        for t in unions(C,n-s,s):
            for i,g in enumerate(C[s]):
                if t and t[0][0]==s and i>t[0][1]: continue
                yield ((s,i),)+t

def screen(g):
    n=len(g); full=(1<<n)-1; k=3*n//8
    adj=[sum(1<<u for u in g[v]) for v in range(n)]
    @lru_cache(None)
    def a(m):
        if not m: return 0
        b=m&-m; return max(a(m^b),1+a((m^b)&~adj[b.bit_length()-1]))
    assert a(full)==k
    ports=[v for v in g if g.degree(v)<3]
    assert all(g.degree(v)==2 for v in ports)
    mins=[]; facial=[]
    if a(full ^ sum(1<<v for v in ports)) < k:
        for r in range(1,min(6,len(ports))+1):
            for S in combinations(ports,r):
                m=sum(1<<v for v in S)
                if any(m&b==b for b in mins) or a(full^m)==k: continue
                mins.append(m)
                h=g.copy(); h.add_edges_from((n,v) for v in S)
                if nx.check_planarity(h)[0]: facial.append(m)
    a.cache_clear()
    return len(ports),tuple(mins),tuple(facial)

def screen_all(C):
    R={}
    for n in (8,16,24,32):
        h=Counter(); raw=Counter(); fac=Counter()
        for i,g in enumerate(C[n]):
            ports,ms,fs=R[n,i]=screen(g)
            h[ports]+=1
            raw.update(m.bit_count() for m in ms)
            fac.update(m.bit_count() for m in fs)
            if fs:
                print("FACIAL",n,i,g6(g).decode(),[hex(m) for m in fs],flush=True)
        print("Component screen",n,"residuals",len(C[n]),"spare sites",sorted(h.items()),
              "minimal hits",sorted(raw.items()),"cofacial",sorted(fac.items()),flush=True)
    bytype=defaultdict(Counter)
    for t in unions(C,32):
        c=bytype[tuple(s for s,i in t)]
        c['residuals']+=1
        sites=sum(R[x][0] for x in t)
        ms=[m for x in t for m in R[x][1]]
        fs=[m for x in t for m in R[x][2]]
        c['with_hit']+=bool(ms)
        c['with_cofacial_hit']+=bool(fs)
        c['with_cofacial_hit_reserving_3']+=any(m.bit_count()+3<=sites for m in fs)
    for t,c in sorted(bytype.items()): print("Residual screen",t,dict(c),flush=True)
'''
(work/"screen.py").write_text(screen_src)
exec(screen_src)
C=defaultdict(list)
for line in data.splitlines():
    g=nx.from_graph6_bytes(line); C[len(g)].append(g)

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using V=vector<M>;
using Clock=chrono::steady_clock;
static inline M bit(int v){return M(1)<<v;}
static inline int pc(M x){return __builtin_popcountll(x);}
static inline int ix(M x){return __builtin_ctzll(x);}
static int n,k,cap;
static M full,A[40],B[40],P[40];
static vector<pair<int,int>> edges;
static vector<int> cuts;
static V clauses,added;
static unordered_map<M,int> memo;
static unordered_set<string> emitted,seen;
static void (*callback)(const M*);
static bool stop,impossible;
static Clock::time_point deadline;

static int alpha(M m){
    if(!m)return 0;
    auto it=memo.find(m); if(it!=memo.end())return it->second;
    int v=ix(m); M rest=m^bit(v);
    int val=1+alpha(rest&~A[v]);
    if(pc(rest&A[v])>=2)val=max(val,alpha(rest));
    memo.emplace(m,val);return val;
}
static void canon(V part,string &best){
    for(;;){
        int old=part.size();
        V splitters=part;
        for(M s:splitters){
            V next;
            for(M cell:part){
                if(!(cell&(cell-1))){next.push_back(cell);continue;}
                M bins[4]={};
                for(M q=cell;q;q&=q-1){int v=ix(q);bins[pc(B[v]&s)]|=bit(v);}
                for(M z:bins)if(z)next.push_back(z);
            }
            part.swap(next);
        }
        if((int)part.size()==old)break;
    }
    if((int)part.size()==n){
        string key(1,char(n)); int acc=0,count=0;
        for(int j=1;j<n;j++){
            M t=B[ix(part[j])];
            for(int i=0;i<j;i++){
                acc=2*acc+!!(part[i]&t);
                if(++count==6){key+=char(acc+63);count=acc=0;}
            }
        }
        if(count)key+=char((acc<<(6-count))+63);
        if(best.empty()||key<best)best=key;
        return;
    }
    int pos=-1,sz=n+1;
    for(int i=0;i<(int)part.size();i++){
        int s=pc(part[i]);if(s>1&&s<sz){sz=s;pos=i;}
    }
    for(M q=part[pos];q;q&=q-1){
        M b=q&-q;
        V child=part;child[pos]^=b;child.insert(child.begin()+pos,b);
        canon(child,best);
    }
}
static void emit(){
    string label((const char*)B,n*sizeof(M));
    if(!emitted.insert(label).second)return;
    M reach=1,todo=1;
    while(todo){int v=ix(todo);todo&=todo-1;M z=B[v]&~reach;reach|=z;todo|=z;}
    if(reach!=full)return;
    string key;canon({full},key);
    if(seen.insert(key).second)callback(B);
}
static void clause(M s){
    for(M h:clauses)if((h&s)==h)return;
    bool possible=false;
    for(M q=s;q;q&=q-1)if(P[ix(q)]&s){possible=true;break;}
    if(!possible){impossible=true;return;}
    clauses.erase(remove_if(clauses.begin(),clauses.end(),
                  [s](M h){return (h&s)==s;}),clauses.end());
    clauses.push_back(s);
}
// Project all (k+1)-set conflicts onto sites, omitting supersets.
static void project(M fixed,M sites,M other,int need){
    if(impossible)return;
    if(alpha(other)>=need){clause(fixed);return;}
    if(!sites||alpha(other|sites)<need)return;
    int v=ix(sites);sites^=bit(v);
    project(fixed,sites,other,need);
    project(fixed|bit(v),sites&~A[v],other&~A[v],need-1);
}
static void solve(){
    int best=10000;vector<pair<int,int>> branch;
    for(M s:clauses){
        bool hit=false;
        for(M e:added)if((e&s)==e){hit=true;break;}
        if(hit)continue;
        if((int)added.size()==cap)return;
        vector<pair<int,int>> opts;
        for(M a=s;a;a&=a-1){
            int u=ix(a);if(pc(B[u])==3)continue;
            for(M b=(a&(a-1))&P[u];b;b&=b-1){
                int v=ix(b);
                if(pc(B[v])<3&&!(B[u]&B[v]))opts.emplace_back(u,v);
            }
        }
        if(opts.empty())return;
        if((int)opts.size()<best){best=opts.size();branch.swap(opts);}
    }
    if(branch.empty()){emit();return;}
    for(auto [u,v]:branch){
        B[u]^=bit(v);B[v]^=bit(u);added.push_back(bit(u)|bit(v));
        solve();
        B[u]^=bit(v);B[v]^=bit(u);added.pop_back();
    }
}
static void process(){
    M sites=0;
    for(int u=0;u<n;u++)if(pc(B[u])<3)sites|=bit(u);
    for(int u=0;u<n;u++){
        P[u]=0;
        if(!(sites&bit(u)))continue;
        for(M q=sites&~(A[u]|bit(u));q;q&=q-1)
            if(!(B[u]&B[ix(q)]))P[u]|=q&-q;
    }
    if(cuts.empty()){
        for(int u=0;u<n;u++)for(M q=P[u]&~(bit(u+1)-1);q;q&=q-1){
            int v=ix(q);B[u]^=bit(v);B[v]^=bit(u);emit();B[u]^=bit(v);B[v]^=bit(u);
        }
        return;
    }
    clauses.clear();impossible=false;
    for(int t=1;t<(1<<(int)cuts.size())&&!impossible;t++){
        M fixed=0,dead=0;int twice=0;
        for(int j=0;j<(int)cuts.size();j++)if(t&(1<<j)){
            auto [u,v]=edges[cuts[j]];fixed|=bit(u)|bit(v);
        }
        for(M q=fixed;q;q&=q-1){M a=A[ix(q)];dead|=a;twice+=pc(a&fixed);}
        if(twice!=2*pc(t))continue;
        M rem=full&~(fixed|dead);
        project(fixed,sites&rem,rem&~sites,k+1-pc(fixed));
    }
    if(!impossible)solve();
}
static void choose(int i,int r){
    if(stop)return;
    if(Clock::now()>deadline){stop=true;return;}
    if(!r){process();return;}
    for(int j=i;j+r<=(int)edges.size()&&!stop;j++){
        auto [u,v]=edges[j];B[u]^=bit(v);B[v]^=bit(u);cuts.push_back(j);
        choose(j+1,r-1);
        cuts.pop_back();B[u]^=bit(v);B[v]^=bit(u);
    }
}
extern "C" int run(int N,const M* a,int r,int maxadd,int ms,void (*cb)(const M*)){
    n=N;k=3*n/8;full=bit(n)-1;cap=maxadd;callback=cb;
    memcpy(A,a,n*sizeof(M));memcpy(B,a,n*sizeof(M));
    if(r<0){string key;canon({full},key);return seen.insert(key).second;}
    deadline=Clock::now()+chrono::milliseconds(ms);stop=false;
    cuts.clear();added.clear();edges.clear();memo.clear();emitted.clear();
    for(int u=0;u<n;u++)for(M q=A[u];q;q&=q-1)if(ix(q)>u)edges.emplace_back(u,ix(q));
    choose(0,r);return !stop;
}
'''
(work/"trade.cpp").write_text(cpp)
cc=shutil.which("g++") or shutil.which("clang++")
if cc:
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(work/"trade.cpp"),
                    "-o",str(work/"trade.so")],check=True)
    lib=ct.CDLL(str(work/"trade.so"))
    M=ct.c_uint64
    CB=ct.CFUNCTYPE(None,ct.POINTER(M))
    lib.run.argtypes=[ct.c_int,ct.POINTER(M),ct.c_int,ct.c_int,ct.c_int,CB]
    def adj(g):
        return (M*len(g))(*(sum(1<<u for u in g[v]) for v in range(len(g))))
    end=time.monotonic()+203
    @CB
    def accept(a):
        h=nx.Graph();h.add_nodes_from(range(32))
        h.add_edges_from((i,j) for i in range(32) for j in range(i+1,32) if a[i]>>j&1)
        if nx.check_planarity(h)[0]:
            C[32].append(h)
    for g in C[32]: assert lib.run(32,adj(g),-1,0,0,accept)
    disc=[nx.disjoint_union_all([C[s][i] for s,i in t]) for t in unions(C,32) if len(t)>1]
    assert len(disc)==44
    done=set()
    for radius in (1,2,3,4):
        queue=C[32][:]+disc
        i=0
        while i<len(queue) and len(C[32])<84 and time.monotonic()<end:
            g=queue[i];i+=1
            code=g6(g);old=len(C[32])
            for r in range(radius+1):
                job=(code,r)
                if job in done: continue
                ms=int(1000*(end-time.monotonic()))
                if ms<1: break
                if lib.run(32,adj(g),r,r+1,ms,accept): done.add(job)
            queue.extend(C[32][old:])
        print("Radius",radius,"parents",i,"of",len(queue),"known",len(C[32]),flush=True)
        if len(C[32])>=84 or time.monotonic()>=end: break
    data=b'\n'.join(g6(g) for n in (8,16,24,32) for g in C[n])+b'\n'
    (work/"cores.g6").write_bytes(data)
else:
    print("No native compiler; screening reconstructed residuals only.",flush=True)
screen_all(C)
print("Archive:",base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
```
