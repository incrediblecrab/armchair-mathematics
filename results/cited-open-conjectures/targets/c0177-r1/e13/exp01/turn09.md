```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from collections import Counter, defaultdict, deque
from ctypes import CDLL, c_int, c_char_p, create_string_buffer
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Glucose4

# Recover missing census inputs: suppress the endpoints of an edge, try
# all three pairings of its four neighbours, then re-expand at any pair
# of disjoint edges. These moves generate seeds, not packing obstructions.
blob='c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z'
cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
using U=uint64_t;
int bit(U x){return __builtin_ctzll(x);}
U B(int x){return U(1)<<x;}
struct G {
    int n,mate[44]{},eid[44][44]{},a[66],b[66],ne=0,found4=0;
    U ng[44]{},allowed[66]{};
    G(int n_):n(n_){}
    void add(int u,int v){ng[u]|=B(v);ng[v]|=B(u);}
    void del(int u,int v){ng[u]^=B(v);ng[v]^=B(u);}
    void factor(int& odd,U* cycles,int* parity,int& nc,bool masks){
        U rem=B(n)-1; odd=nc=0;
        while(rem){
            int u=bit(rem),p=mate[u],len=0;U es=0;
            while((rem>>u)&1){
                rem^=B(u);++len;
                U z=ng[u]&~(B(p)|B(mate[u]));
                int v=bit(z);
                if(masks)es|=B(eid[u][v]);
                p=u;u=v;
            }
            parity[nc]=len%2;odd+=len%2;cycles[nc++]=es;
        }
    }
    bool rec(U s,bool screen){
        if(!s){
            U cyc[16],all=0,od=0;int par[16],num,k;
            factor(num,cyc,par,k,screen);
            if(!screen){if(num==4)found4=1;return num<4;}
            if(num>4)return false;
            for(int i=0;i<k;++i){all|=cyc[i];if(par[i])od|=cyc[i];}
            // A matching avoiding both expanded edges extends by the
            // new joining edge. Subdivision flips the parity of each
            // of two distinct hit cycles, or neither if they coincide.
            for(int i=0;i<k;++i){
                U bad=0;
                if(num==0)bad=all;
                if(num==2)bad=par[i]?all:(od|cyc[i]);
                if(num==4&&par[i])bad=od&~cyc[i];
                if(bad)for(U x=cyc[i];x;x&=x-1)allowed[bit(x)]&=~bad;
            }
            return false;
        }
        int u=bit(s);
        for(U z=ng[u]&s;z;z&=z-1){
            int v=bit(z);mate[u]=v;mate[v]=u;
            if(rec(s^B(u)^B(v),screen))return true;
        }
        return false;
    }
    bool girth5(){
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            U c=ng[i]&ng[j];
            if((c&&(ng[i]&B(j)))||(c&(c-1)))return false;
        }
        return true;
    }
};
extern "C" int expand(const unsigned char*x,unsigned char*out){
    G g(42);
    for(int u=0;u<42;++u)for(int j=0;j<3;++j){
        int v=x[3*u+j];if(v<=u)continue;
        int i=g.ne++;g.a[i]=u;g.b[i]=v;g.eid[u][v]=g.eid[v][u]=i;g.add(u,v);
    }
    assert(g.ne==63);
    for(int i=0;i<63;++i)for(int j=i+1;j<63;++j)
        if(g.a[i]!=g.a[j]&&g.a[i]!=g.b[j]&&g.b[i]!=g.a[j]&&g.b[i]!=g.b[j])
            g.allowed[i]|=B(j);
    g.rec(B(42)-1,true);
    int cnt=0;
    for(int i=0;i<63;++i)for(U z=g.allowed[i];z;z&=z-1){
        int j=bit(z),a=g.a[i],b=g.b[i],c=g.a[j],d=g.b[j];
        G h(44);std::copy(g.ng,g.ng+42,h.ng);
        h.del(a,b);h.del(c,d);h.add(a,42);h.add(b,42);h.add(c,43);h.add(d,43);h.add(42,43);
        if(h.girth5()&&!h.rec(B(44)-1,false)&&h.found4){
            out[4*cnt]=a;out[4*cnt+1]=b;out[4*cnt+2]=c;out[4*cnt+3]=d;++cnt;
        }
    }
    return cnt;
}
'''
def edge(u,v):return (u,v) if u<v else (v,u)
def adj(n,E):
    g=[[] for _ in range(n)]
    for u,v in E:
        assert 0<=u<v<n
        g[u].append(v);g[v].append(u)
    assert all(len(s)==len(set(s))==3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)
def edges(g):
    return frozenset((u,v) for u,ns in enumerate(g) for v in ns if u<v)
def ds(g):
    n=len(g);rows=[]
    for u in range(n):
        d=[-1]*n;d[u]=0;q=[u]
        for v in q:
            for w in g[v]:
                if d[w]<0:d[w]=d[v]+1;q.append(w)
        if len(q)<n:return None
        rows.append(d)
    return rows
def canonical(g,d):
    n=len(g)
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
    def branch(c):
        k=len(set(c))
        while k<n:
            c=rank([(c[u],*sorted(c[v] for v in g[u])) for u in range(n)])
            h=len(set(c))
            if h==k:break
            k=h
        if k==n:
            return bytes(z for u in sorted(range(n),key=c.__getitem__)
                         for z in sorted(c[v] for v in g[u]))
        cell=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        return min(branch(c[:u]+[k]+c[u+1:]) for u in range(n) if c[u]==cell)
    return branch(rank([tuple(sorted(row)) for row in d]))
def cyclic4(g):
    E=sorted(edges(g));ix={e:i for i,e in enumerate(E)}
    q=[0];p={0:None};dep={0:0};tree=set()
    for u in q:
        for v in g[u]:
            if v not in p:
                p[v]=u;dep[v]=1+dep[u];q.append(v);tree.add(edge(u,v))
    assert len(q)==len(g)
    sig=[0]*len(E)
    for k,(u,v) in enumerate(sorted(set(E)-tree)):
        b=1<<k;sig[ix[edge(u,v)]]=b
        while u!=v:
            if dep[u]<dep[v]:u,v=v,u
            sig[ix[edge(u,p[u])]]|=b;u=p[u]
    if 0 in sig or len(set(sig))<len(sig):return False
    ids={b:i for i,b in enumerate(sig)}
    for i,j in combinations(range(len(E)),2):
        k=ids.get(sig[i]^sig[j],-1)
        if k>j and not(set(E[i])&set(E[j])&set(E[k])):return False
    return True
def nxgraph(g):
    h=nx.Graph();h.add_nodes_from(range(len(g)));h.add_edges_from(edges(g))
    return h
def g6(g):return nx.to_graph6_bytes(nxgraph(g),header=False).strip()
def rup(F,P):
    db=[];occ=defaultdict(list);units=[];steps=0
    def add(c):
        for x in c:occ[x].append(len(db))
        if len(c)==1:units.append(c[0])
        db.append(tuple(c))
    for c in F:add(c)
    for line in P:
        if line.startswith("d "):continue
        row=list(map(int,line.split()));assert row[-1]==0 and 0 not in row[:-1]
        c=row[:-1];truth=set();q=deque(units+[-x for x in c]);clash=False
        while q and not clash:
            x=q.popleft()
            if -x in truth:clash=True;break
            if x in truth:continue
            truth.add(x)
            for i in occ[-x]:
                s=db[i]
                if any(v in truth for v in s):continue
                rem=[v for v in s if -v not in truth]
                if not rem:clash=True;break
                if len(rem)==1:q.append(rem[0])
        assert clash
        steps+=1
        if not c:return steps
        add(c)
    raise AssertionError("no checked empty clause")
def pack(g,d):
    n=len(g);R=(1,1,2,3);F=[]
    for u in range(n):
        X=[4*u+i+1 for i in range(4)]
        F.append(X);F.extend([-a,-b] for a,b in combinations(X,2))
        for v in range(u+1,n):
            F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if d[u][v]<=r)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        if not s.solve():
            P=s.get_proof()
            print("COUNTEREXAMPLE",g6(g).decode(),len(F),rup(F,P),
                  b85encode(compress("\n".join(P).encode())).decode(),flush=True)
            raise SystemExit
        m=set(s.get_model())
    cl=[[i for i in range(4) if 4*u+i+1 in m] for u in range(n)]
    assert all(len(c)==1 for c in cl);c=[a[0] for a in cl]
    for u in range(n):
        z={u}
        for _ in range(R[c[u]]):z|={v for w in z for v in g[w]}
        assert all(c[v]!=c[u] for v in z-{u})
    assert nx.is_bipartite(nxgraph(g).subgraph([u for u in range(n) if c[u]<2]))
    return "".join("ABCD"[i] for i in c)
def reductions(g):
    E=edges(g)
    for u,v in sorted(E):
        a,b=[w for w in g[u] if w!=v]
        c,d=[w for w in g[v] if w!=u]
        if len({a,b,c,d})<4:continue
        ix={w:i for i,w in enumerate(w for w in range(44) if w not in (u,v))}
        rem={e for e in E if u not in e and v not in e}
        for pair in [[edge(a,b),edge(c,d)],[edge(a,c),edge(b,d)],[edge(a,d),edge(b,c)]]:
            if any(e in rem for e in pair):continue
            h=adj(42,[(ix[x],ix[y]) for x,y in rem|set(pair)])
            yield h

seeds=[]
for line in decompress(b85decode(blob)).splitlines():
    h=nx.from_graph6_bytes(line)
    seeds.append(adj(44,[edge(u,v) for u,v in h.edges]))
known={canonical(g,ds(g)) for g in seeds}
assert len(known)==len(seeds)==21
basekeys=set();rejected=set();labelled=set();start=monotonic();stat=Counter()
with TemporaryDirectory() as td:
    p=Path(td);(p/"move.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(p/"move.cpp"),"-o",str(p/"move.so")],check=True)
    lib=CDLL(str(p/"move.so"));lib.expand.argtypes=[c_char_p,c_char_p];lib.expand.restype=c_int
    buf=create_string_buffer(4*1953)
    i=0
    while i<len(seeds) and monotonic()-start<230:
        for h in reductions(seeds[i]):
            stat["reductions"]+=1
            d=ds(h)
            if d is None:continue
            k=canonical(h,d)
            if k in basekeys:continue
            basekeys.add(k)
            # Work in canonical labels so the same reduced graph is used
            # only once, regardless of which parent or pairing produced it.
            raw=k;h=[raw[s:s+3] for s in range(0,len(raw),3)];E=edges(h)
            cnt=lib.expand(raw,buf);assert 0<=cnt<=1953
            data=buf.raw[:4*cnt];stat["odd4_expansions"]+=cnt
            for j in range(0,len(data),4):
                a,b,c,d=data[j:j+4]
                G=adj(44,(E-{(a,b),(c,d)})|{(a,42),(b,42),(c,43),(d,43),(42,43)})
                rawg=bytes(v for ns in G for v in ns)
                if rawg in labelled:continue
                labelled.add(rawg)
                D=ds(G);key=canonical(G,D)
                if key in known or key in rejected:continue
                if not cyclic4(G):
                    rejected.add(key);continue
                known.add(key);word=pack(G,D);seeds.append(G)
                print("NEW",len(seeds)-1,"from parent",i,"witness",word,flush=True)
        i+=1
        print("expanded parents",i,"of",len(seeds),"distinct order42 bases",len(basekeys),
              "elapsed",round(monotonic()-start,1),flush=True)
print("CLOSURE",i==len(seeds),"seeds",len(seeds),"stats",dict(stat),
      "rejected isoclasses lacking cyclic connectivity four",len(rejected))
print("NEW_SEEDS_B85",b85encode(compress(b"\n".join(g6(g) for g in seeds[21:]),9)).decode())
```
