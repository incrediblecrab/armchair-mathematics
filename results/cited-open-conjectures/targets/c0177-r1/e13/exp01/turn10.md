```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from collections import Counter
from ctypes import CDLL, c_char_p, c_int, c_void_p, string_at
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Glucose4

# Reconstruct further census inputs. The earlier closure used only switches
# supported by a particular factor; census recovery here permits arbitrary
# two- and three-edge exchanges. Only the original single matching switch
# will be used for the target experiment on any additional seeds.
blobs = [
'c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z',
'c-p0ru?~Yk2!{8*6d*R#IM7SFqjBiaq3^#HxYM&!hh8F)Uk<(>UmMgTpsWnYpoXeUFoN+C9{{5u0$HoBlH@BrJ&Yy9RHJ4k53D5%__)4b%{ExC&yxrB=bm)~^n=^w^(S967Hbn8Ax_B`v-wV)uU?|0#G2J+*I#^i<id{SwqbE|LSpEA3$zAo4XfIR8Cr7e65k%u@SNI%x)(f+Y5UX6ChwiT*;0Og^SK?`Q}!OkA)&+`Q3a(~j^0bw_LruP2@-Qk@M$PFwm!iQGCFx0a(fhuU6U7Mbz|i{@m=`?|GlT6'
]

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using U=uint64_t;
using namespace std;
static inline U B(int i){return U(1)<<i;}
static inline int bit(U s){return __builtin_ctzll(s);}
static vector<unsigned char> records;
struct Search {
    U ng[44]{};
    int a[66],b[66],mate[44]{},ne=0;
    bool four=false;
    void put(int u,int v){ng[u]|=B(v);ng[v]|=B(u);}
    void del(int u,int v){ng[u]^=B(v);ng[v]^=B(u);}
    bool safe(int u,int v){
        if(u==v || (ng[u]&B(v)) || (ng[u]&ng[v]))return false;
        for(U z=ng[u];z;z&=z-1)if(ng[bit(z)]&ng[v])return false;
        return true;
    }
    bool smaller(U s){
        if(!s){
            U t=B(44)-1;int odds=0;
            while(t){
                int u=bit(t),p=mate[u],len=0;
                do{
                    t^=B(u);++len;
                    int v=bit(ng[u]&~(B(p)|B(mate[u])));
                    p=u;u=v;
                }while(t&B(u));
                odds+=len&1;
                if(odds>4)return false;
            }
            if(odds==4)four=true;
            return odds<4;
        }
        int u=bit(s);
        for(U z=ng[u]&s;z;z&=z-1){
            int v=bit(z);mate[u]=v;mate[v]=u;
            if(smaller(s^B(u)^B(v)))return true;
        }
        return false;
    }
    bool cyclic4(){
        // Columns of a fundamental-cycle matrix: a subset is a cut-space
        // vector iff its XOR is zero. In a cubic graph reject all cuts of
        // size 1,2 and all cuts of size 3 except a full vertex star.
        int pa[44],dep[44]{},q[44]={0},pe[44]{},id[44][44]{};
        int na[66],nb[66],cnt=0;uint32_t sig[66]{};
        for(int u=0;u<44;++u)for(U z=ng[u];z;z&=z-1){
            int v=bit(z);if(u<v){na[cnt]=u;nb[cnt]=v;id[u][v]=id[v][u]=cnt++;}
        }
        assert(cnt==66);
        fill(pa,pa+44,-1);pa[0]=0;
        int seen=1;
        for(int i=0;i<seen;++i){
            int u=q[i];
            for(U z=ng[u];z;z&=z-1){int v=bit(z);
                if(pa[v]<0){pa[v]=u;dep[v]=1+dep[u];pe[v]=id[u][v];q[seen++]=v;}}
        }
        if(seen!=44)return false;
        int h=0;
        for(int i=0;i<66;++i){
            int u=na[i],v=nb[i];if(pa[u]==v||pa[v]==u)continue;
            uint32_t s=uint32_t(1)<<h++;sig[i]=s;
            while(u!=v){
                if(dep[u]<dep[v])swap(u,v);
                sig[pe[u]]|=s;u=pa[u];
            }
        }
        assert(h==23);
        array<pair<uint32_t,int>,66> list;
        for(int i=0;i<66;++i)list[i]={sig[i],i};
        sort(list.begin(),list.end());
        if(!list[0].first)return false;
        for(int i=1;i<66;++i)if(list[i].first==list[i-1].first)return false;
        for(int i=0;i<66;++i)for(int j=i+1;j<66;++j){
            uint32_t s=sig[i]^sig[j];
            auto it=lower_bound(list.begin(),list.end(),make_pair(s,-1));
            if(it==list.end()||it->first!=s||it->second<=j)continue;
            int k=it->second;
            if(!((na[i]==na[j]||na[i]==nb[j])&&(na[i]==na[k]||na[i]==nb[k])) &&
               !((nb[i]==na[j]||nb[i]==nb[j])&&(nb[i]==na[k]||nb[i]==nb[k])))return false;
        }
        return true;
    }
    void moves(int k,int i,int j,int l){
        int ids[3]={i,j,l};
        for(int z=0;z<k;++z)del(a[ids[z]],b[ids[z]]);
        for(int m=0;m<(k==2?2:8);++m){
            int x[3]{},y[3]{},added=0;
            for(int z=0;z<k;++z){
                x[z]=a[ids[z]];y[z]=b[ids[z]];
                if(m&(1<<z))swap(x[z],y[z]);
            }
            for(int z=0;z<k;++z){
                int u=y[z],v=x[(z+1)%k];
                bool old=false;
                for(int t=0;t<k;++t)
                    if(min(u,v)==a[ids[t]]&&max(u,v)==b[ids[t]])old=true;
                if(old||!safe(u,v))break;
                put(u,v);++added;
            }
            if(added==k){
                four=false;
                if(!smaller(B(44)-1)&&four&&cyclic4()){
                    records.push_back(k);
                    for(int t=0;t<3;++t){records.push_back(x[t]);records.push_back(y[t]);}
                }
            }
            while(added){int z=--added;del(y[z],x[(z+1)%k]);}
        }
        for(int z=0;z<k;++z)put(a[ids[z]],b[ids[z]]);
    }
    void run(const unsigned char* es,const unsigned char* maps,int nm){
        for(int i=0;i<66;++i){a[i]=es[2*i];b[i]=es[2*i+1];put(a[i],b[i]);}
        for(int i=0;i<66;++i)for(int j=i+1;j<66;++j){
            for(int l=-1;l<66;++l){
                if(l>=0&&l<=j)continue;
                int k=l<0?2:3;
                bool first=true;
                for(int h=0;h<nm;++h){
                    auto f=maps+66*h;
                    array<int,3> t={f[i],f[j],l<0?99:int(f[l])};
                    sort(t.begin(),t.end());
                    if(t<array<int,3>{i,j,l<0?99:l}){first=false;break;}
                }
                if(first)moves(k,i,j,l);
            }
        }
    }
};
extern "C" int run(const unsigned char*es,const unsigned char*maps,int nm){
    records.clear();Search s;s.run(es,maps,nm);return records.size();
}
extern "C" const unsigned char* data(){return records.data();}
'''

def edge(a,b):
    return min(a,b),max(a,b)

def edges(g):
    return sorted(edge(a,b) for a,b in g.edges)

def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip()

def invariant(g):
    ns=[tuple(g[u]) for u in range(len(g))]
    ds=[nx.single_source_shortest_path_length(g,u) for u in range(len(g))]
    rows=[tuple(sorted(d.values())) for d in ds]
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
    def refine(c):
        while True:
            r=rank([(c[u],*sorted(c[v] for v in ns[u])) for u in range(len(g))])
            if len(set(r))==len(set(c)):return r
            c=r
    initial=refine(rank(rows))
    def branch(c):
        if len(set(c))==len(g):
            return bytes(z for u in sorted(g,key=c.__getitem__) for z in sorted(c[v] for v in ns[u]))
        cell=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        k=len(set(c))
        return min(branch(refine(c[:u]+[k]+c[u+1:])) for u in g if c[u]==cell)
    return branch(initial),initial

def autos(g):
    E=edges(g);ix={e:i for i,e in enumerate(E)}
    _,c=invariant(g)
    nx.set_node_attributes(g,dict(enumerate(c)),"cell")
    matcher=nx.algorithms.isomorphism.GraphMatcher(g,g,node_match=lambda a,b:a["cell"]==b["cell"])
    maps=[bytes(ix[edge(p[a],p[b])] for a,b in E) for p in matcher.isomorphisms_iter()]
    assert bytes(range(66)) in maps
    return bytes(x for e in E for x in e),b"".join(maps),len(maps)

def rup(F,P):
    db=[tuple(cl) for cl in F];steps=0
    for line in P:
        if line.startswith("d "):continue
        row=list(map(int,line.split()));assert row[-1]==0 and 0 not in row[:-1]
        cl=row[:-1];truth={-x for x in cl}
        clash=any(-x in truth for x in truth)
        while not clash:
            old=len(truth)
            for c in db:
                if any(x in truth for x in c):continue
                rem=[x for x in c if -x not in truth]
                if not rem:clash=True;break
                if len(rem)==1:truth.add(rem[0])
            if old==len(truth):break
        assert clash
        steps+=1
        if not cl:return steps
        db.append(tuple(cl))
    raise AssertionError("no checked empty clause")

def pack(g):
    R=(1,1,2,3);F=[]
    for u in g:
        X=[4*u+i+1 for i in range(4)]
        F.append(X);F.extend([-a,-b] for a,b in combinations(X,2))
        d=nx.single_source_shortest_path_length(g,u,cutoff=3)
        for v in sorted(d):
            if v>u:F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if d[v]<=r)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        if not s.solve():
            P=s.get_proof()
            print("COUNTEREXAMPLE",g6(g).decode(),len(F),rup(F,P),
                  b85encode(compress("\n".join(P).encode())).decode(),flush=True)
            raise SystemExit
        m=set(s.get_model())
    cl=[[i for i in range(4) if 4*u+i+1 in m] for u in range(len(g))]
    assert all(len(a)==1 for a in cl);c=[a[0] for a in cl]
    for u in g:
        z={u}
        for _ in range(R[c[u]]):z|={v for w in z for v in g[w]}
        assert all(c[v]!=c[u] for v in z-{u})
    assert nx.is_bipartite(g.subgraph([u for u in g if c[u]<2]))
    return "".join("ABCD"[i] for i in c)

seeds=[nx.from_graph6_bytes(line) for b in blobs for line in decompress(b85decode(b)).splitlines()]
known={invariant(g)[0] for g in seeds}
assert len(known)==len(seeds)==25
start=monotonic()
with TemporaryDirectory() as td:
    p=Path(td);(p/"seeds.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(p/"seeds.cpp"),"-o",str(p/"seeds.so")],check=True)
    lib=CDLL(str(p/"seeds.so"));lib.run.argtypes=[c_char_p,c_char_p,c_int];lib.run.restype=c_int
    lib.data.argtypes=[];lib.data.restype=c_void_p
    todo=list(range(21,25))+list(range(21))
    pos=0
    while pos<len(todo) and monotonic()-start<225:
        i=todo[pos];pos+=1
        g=seeds[i];es,maps,nm=autos(g)
        n=lib.run(es,maps,nm)
        rec=string_at(lib.data(),n) if n else b""
        assert n%7==0
        for j in range(0,n,7):
            k=rec[j]
            old=[tuple(rec[j+1+2*t:j+3+2*t]) for t in range(k)]
            new=[(old[t][1],old[(t+1)%k][0]) for t in range(k)]
            h=g.copy()
            h.remove_edges_from(old);h.add_edges_from(new)
            assert all(d==3 for _,d in h.degree()) and nx.is_connected(h)
            key,_=invariant(h)
            if key in known:continue
            known.add(key);word=pack(h);todo.append(len(seeds));seeds.append(h)
            print("NEW",len(seeds)-1,"parent",i,"remove",old,"add",new,
                  "graph6",g6(h).decode(),"witness",word,flush=True)
        print("PARENT",i,"group",nm,"retained moves",n//7,"total seeds",len(seeds),
              "seconds",round(monotonic()-start,1),flush=True)
    print("CLOSED",pos==len(todo),"inspected",pos,"of",len(todo),"remaining",todo[pos:])
print("EXTRA_SEEDS_B85",b85encode(compress(b"\n".join(g6(g) for g in seeds[25:]),9)).decode())
```
