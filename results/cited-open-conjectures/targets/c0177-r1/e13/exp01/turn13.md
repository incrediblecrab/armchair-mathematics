```python
from base64 import b85decode
from zlib import decompress
from collections import Counter
from ctypes import CDLL, POINTER, c_char_p, c_uint64
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from itertools import combinations
from time import monotonic
import subprocess
import networkx as nx

# All 54,619 unrestricted CNFs were SAT. Measure whether any switch
# actually increases the minimum number of 3-packing vertices needed.
blobs = [
'c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z',
'c-p0ru?~Yk2!{8*6d*R#IM7SFqjBiaq3^#HxYM&!hh8F)Uk<(>UmMgTpsWnYpoXeUFoN+C9{{5u0$HoBlH@BrJ&Yy9RHJ4k53D5%__)4b%{ExC&yxrB=bm)~^n=^w^(S967Hbn8Ax_B`v-wV)uU?|0#G2J+*I#^i<id{SwqbE|LSpEA3$zAo4XfIR8Cr7e65k%u@SNI%x)(f+Y5UX6ChwiT*;0Og^SK?`Q}!OkA)&+`Q3a(~j^0bw_LruP2@-Qk@M$PFwm!iQGCFx0a(fhuU6U7Mbz|i{@m=`?|GlT6',
'c-p;@F$;r042Adpsh4YnLmX0}dn^te9Q^-VlbnY_K`B^o2uXZ-es`G|<zxs8gBYSD!U+wO2mb(a0SS<FQI}SZG`%e}y*HEBu6cRJ(uaWSK&m5QLnZH83+9bS=<Zk#jkih9<clAl%QybShXX#Rxt_0xb@%<mDx#hJ%4YO0?}snG;(HBWFtTBpEe0FTDJvP@fW^QUM|C|`cc_IfZ%MO-FziD3OzT|=J7lxplDF22d$UG+-tv6_1kC&5'
]
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
using U=uint64_t;
inline U B(int i){return U(1)<<i;}
inline int bit(U s){return __builtin_ctzll(s);}
inline int sz(U s){return __builtin_popcountll(s);}
struct Search{
    U all=B(44)-1,nb[44]{},blockC[44]{},blockD[44]{},C=0,D=0,visits=0;
    std::vector<U> small;
    U expand(U s){
        U z=s;for(;s;s&=s-1)z|=nb[bit(s)];
        return z;
    }
    void paths(int root,int first,int u,U path,int len){
        if(len>=3 && len%2 && first<u && (nb[u]&B(root)))small.push_back(path);
        if(len==7)return;
        for(U z=nb[u]&~path&~(B(root+1)-1);z;z&=z-1){
            int v=bit(z);paths(root,first,v,path|B(v),len+1);
        }
    }
    U oddcycle(U alive){
        int p[44],d[44],q[44];U seen=0;
        for(U left=alive;left;left=alive&~seen){
            int root=bit(left),tail=1;q[0]=root;
            seen|=B(root);p[root]=root;d[root]=0;
            for(int i=0;i<tail;++i){
                int u=q[i];
                for(U z=nb[u]&alive;z;z&=z-1){
                    int v=bit(z);
                    if(!(seen&B(v))){
                        seen|=B(v);p[v]=u;d[v]=1+d[u];q[tail++]=v;
                    }else if((d[u]&1)==(d[v]&1)){
                        int a=u,b=v;U cy=0;
                        while(a!=b){
                            if(d[a]<d[b])std::swap(a,b);
                            cy|=B(a);a=p[a];
                        }
                        return cy|B(a);
                    }
                }
            }
        }
        return 0;
    }
    bool solve(U c,U d,U ac,U ad,int left){
        ++visits;
        U selected=c|d,cy=0;
        if(!left)ad=0;
        int score=1000;
        for(U z:small)if(!(z&selected)){
            int h=sz(z&ac)+sz(z&ad);
            if(!h)return false;
            if(h<score){score=h;cy=z;}
        }
        if(!cy)cy=oddcycle(all^selected);
        if(!cy){C=c;D=d;return true;}
        // Any completion meets this odd cycle. Branch on its first
        // selected vertex, trying both legal colours before excluding it.
        for(U z=cy&(ac|ad);z;z&=z-1){
            int v=bit(z);U b=B(v);
            if((ac&b)&&solve(c|b,d,ac&~blockC[v],ad&~b,left))return true;
            if((ad&b)&&solve(c,d|b,ac&~b,ad&~blockD[v],left-1))return true;
            ac&=~b;ad&=~b;
        }
        return false;
    }
};
extern "C" void optimum(const unsigned char*x,U*out){
    Search t;
    for(int u=0;u<44;++u)for(int j=0;j<3;++j)t.nb[u]|=B(x[3*u+j]);
    for(int u=0;u<44;++u){
        t.blockC[u]=t.expand(t.expand(B(u)));
        t.blockD[u]=t.expand(t.blockC[u]);
        for(U z=t.nb[u]&~(B(u+1)-1);z;z&=z-1){
            int v=bit(z);t.paths(u,v,v,B(u)|B(v),2);
        }
    }
    std::sort(t.small.begin(),t.small.end());
    t.small.erase(std::unique(t.small.begin(),t.small.end()),t.small.end());
    for(int k=0;k<=44;++k){
        t.visits=0;
        if(t.solve(0,0,t.all,t.all,k)){
            assert(sz(t.D)==k);out[0]=t.C;out[1]=t.D;out[2+k]=t.visits;
            return;
        }
        out[2+k]=t.visits;
    }
    assert(false);
}
'''
def edge(u,v):
    return min(u,v),max(u,v)

def adj(E):
    g=[[] for _ in range(44)]
    for u,v in E:
        assert 0<=u<v<44
        g[u].append(v);g[v].append(u)
    assert all(len(s)==len(set(s))==3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)

def switch_pairs(g):
    mate=[-1]*44;out=set()
    def f(mask,M):
        if not mask:
            rem=set(range(44));odd=0
            while rem:
                u=next(iter(rem));p=mate[u];n=0
                while u in rem:
                    rem.remove(u);n+=1
                    p,u=u,next(v for v in g[u] if v!=p and v!=mate[u])
                odd+=n%2
            if odd==4:out.update(combinations(M,2))
            return
        b=mask&-mask;u=b.bit_length()-1
        for v in g[u]:
            if mask>>v&1:
                mate[u]=v;mate[v]=u;M.append((u,v))
                f(mask^b^(1<<v),M);M.pop()
    f((1<<44)-1,[])
    return sorted(out)

def distances(g):
    ds=[]
    for u in range(44):
        d=[-1]*44;d[u]=0;q=[u]
        for v in q:
            for w in g[v]:
                if d[w]<0:d[w]=1+d[v];q.append(w)
        if len(q)<44:return None
        ds.append(d)
    return ds

def canonical(g,d):
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
    def branch(c):
        k=len(set(c))
        while k<44:
            c=rank([(c[u],*sorted(c[v] for v in g[u])) for u in range(44)])
            h=len(set(c))
            if h==k:break
            k=h
        if k==44:
            return bytes(z for u in sorted(range(44),key=c.__getitem__)
                         for z in sorted(c[v] for v in g[u]))
        cell=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        return min(branch(c[:u]+[k]+c[u+1:]) for u in range(44) if c[u]==cell)
    return branch(rank([bytes(sorted(row)) for row in d]))

def checked_optimum(g,ds,lib):
    a=(c_uint64*47)()
    lib.optimum(bytes(v for ns in g for v in ns),a)
    C,D=({v for v in range(44) if m>>v&1} for m in a[:2])
    assert not C&D
    assert all(ds[u][v]>=3 for u,v in combinations(C,2))
    assert all(ds[u][v]>=4 for u,v in combinations(D,2))
    c=["C" if u in C else "D" if u in D else None for u in range(44)]
    for u in range(44):
        if c[u] is not None:continue
        c[u]="A";q=[u]
        for v in q:
            for w in g[v]:
                if c[w] is None:c[w]="B" if c[v]=="A" else "A";q.append(w)
                assert c[w]!=c[v]
    return len(D),"".join(c),list(a[2:3+len(D)])

lines=[line for b in blobs for line in decompress(b85decode(b)).splitlines()]
assert len(lines)==31
seen={};hist=Counter();change=Counter();example=None;best=(-1,-1)
start=monotonic()
with TemporaryDirectory() as td:
    p=Path(td);(p/"opt.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(p/"opt.cpp"),"-o",str(p/"opt.so")],check=True)
    lib=CDLL(str(p/"opt.so"))
    lib.optimum.argtypes=[c_char_p,POINTER(c_uint64)];lib.optimum.restype=None
    for i,line in enumerate(lines):
        base=nx.from_graph6_bytes(line);E=frozenset(edge(u,v) for u,v in base.edges())
        g=adj(E);seedmin,_,_=checked_optimum(g,distances(g),lib)
        assert seedmin==int(i in {1,6,9,10,16,18,21,22,25,26,27,28})
        local=set()
        for e,f in switch_pairs(g):
            (a,b),(c,d)=e,f
            for new in [(edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))]:
                if any(x in E for x in new):continue
                es=(E-{e,f})|set(new);h=adj(es);ds=distances(h)
                if ds is None:continue
                k=canonical(h,ds)
                if k in local:continue
                local.add(k)
                if k not in seen:
                    opt,word,nodes=checked_optimum(h,ds,lib)
                    seen[k]=opt;hist[opt]+=1
                else:opt=seen[k]
                change[(seedmin,opt)]+=1
                if (opt,opt-seedmin)>best:
                    best=(opt,opt-seedmin)
                    check,word,nodes=checked_optimum(h,ds,lib);assert check==opt
                    gg=nx.Graph();gg.add_nodes_from(range(44));gg.add_edges_from(es)
                    example=(i,e,f,new,seedmin,opt,nx.to_graph6_bytes(gg,header=False).strip().decode(),
                             word,nodes)
                    print("new extremum:",example,flush=True)
        print("parent",i,"distinct switched graphs so far",len(seen),"minima",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,1),flush=True)
digest=sha256(b"".join(sorted(seen))).hexdigest()
assert len(seen)==54619 and digest=="377e1db829db1d4e94405b9cc43b80e9a7b0aae0ee39fd29cd33bc300403239e"
print("EXACT MINIMUM |D|, globally deduplicated:",dict(sorted(hist.items())))
print("Seed to target minima, deduplicating within each parent:",dict(sorted(change.items())))
print("Extremal example: seed, old edges, new edges, old/new optimum, graph6, witness, search nodes by bound:",example)
```
