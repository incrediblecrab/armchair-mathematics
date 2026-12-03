```python
import ctypes as ct
import itertools as it
import math
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="p6m10_"))
libpath = work / "check.so"
src = r'''
#include <cstdint>
#include <algorithm>
using M = uint64_t;
static int pc(M x){return __builtin_popcountll(x);}
static int ix(M x){return __builtin_ctzll(x);}
static M bit(int i){return M(1)<<i;}
struct Check {
    M f[48], all; int n,s, *out, path[6];
    bool walk(M choices,M unused,int i){
        while(choices){
            M z=choices&-choices; choices-=z;
            int u=ix(z); path[i]=u;
            if(i==5 || walk((unused^z)&~f[u],unused^z,i+1)) return true;
        }
        return false;
    }
    bool centers(M cand,M c,M blocked,int need){
        if(!need){
            M rest=all&~(c|blocked);
            if(pc(rest)<6 || !walk(rest,rest,0)) return false;
            if(out){
                int j=0;
                for(M q=c;q;q&=q-1) out[j++]=ix(q);
                for(int u:path) out[j++]=u;
            }
            return true;
        }
        while(pc(cand)>=need){
            M z=cand&-cand; cand-=z;
            M nb=blocked|f[ix(z)];
            if(pc(nb)<=4 && centers(cand&~nb,c|z,nb,need-1)) return true;
        }
        return false;
    }
    bool query(int x,int y,int *cert){
        out=cert;
        if(x>=0){f[x]^=bit(y); f[y]^=bit(x);}
        M cand=all;
        if(x>=0) cand&=~(f[x]|f[y]);
        for(M q=cand;q;q&=q-1){
            int i=ix(q); if(pc(f[i])>4) cand^=bit(i);
        }
        bool ok=centers(cand,0,0,s);
        if(x>=0){f[x]^=bit(y); f[y]^=bit(x);}
        return ok;
    }
    Check(int N,const M *F):all(bit(N)-1),n(N),s(N-10){
        std::copy(F,F+N,f);
    }
};
extern "C" int assess(int n,const M *f){
    Check c(n,f);
    if(c.query(-1,-1,nullptr)) return 0;
    for(int i=0;i<n;++i)
        for(M q=f[i]&~(bit(i+1)-1);q;q&=q-1)
            if(!c.query(i,ix(q),nullptr)) return 1;
    return 2;
}
extern "C" int witness(int n,const M *f,int x,int y,int *out){
    Check c(n,f); return c.query(x,y,out);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler"
subprocess.run([compiler, "-O3", "-std=c++17", "-shared", "-fPIC",
                "-x", "c++", "-", "-o", str(libpath)], input=src, text=True, check=True)
lib = ct.CDLL(str(libpath))
U = ct.c_uint64
lib.assess.argtypes = [ct.c_int, ct.POINTER(U)]
lib.witness.argtypes = [ct.c_int, ct.POINTER(U), ct.c_int, ct.c_int, ct.POINTER(ct.c_int)]
print("Reusable verifier:", libpath, flush=True)

def evaluate(f):
    return lib.assess(len(f), (U*len(f))(*f))

def certificates(f):
    n=len(f); s=n-10
    arr=(U*n)(*f); out=(ct.c_int*n)()
    assert not lib.witness(n,arr,-1,-1,out)
    edges=[(i,j) for i in range(n) for j in range(i+1,n) if f[i]>>j&1]
    print("WITNESS s,n,D,F:",s,n,len(edges),edges)
    for x,y in edges:
        assert lib.witness(n,arr,x,y,out)
        c,p=list(out[:s]),list(out[s:s+6])
        assert len(set(c+p))==s+6
        required=list(it.combinations(c,2))+list(it.product(c,p))+list(zip(p,p[1:]))
        assert all(not(f[i]>>j&1) or {i,j}=={x,y} for i,j in required)
        print((x,y),c,p)

# Positive control: four universal vertices joined to the order-10 tree
# with three branches, each consisting of one parent and two leaves.
g=nx.Graph()
g.add_nodes_from(range(14))
g.add_edges_from((i,j) for i in range(4) for j in range(i+1,14))
for b in range(3):
    p=5+3*b
    g.add_edges_from([(4,p),(p,p+1),(p,p+2)])
def complement_rows(g):
    return [sum(1<<j for j in g if i!=j and not g.has_edge(i,j)) for i in g]
assert evaluate(complement_rows(g))==2
g.add_edge(4,6)
assert evaluate(complement_rows(g))==0
assert evaluate(complement_rows(nx.empty_graph(14)))==1

# d=8: B=G[A]. Write b=|E(B)|, q=#cross incidences, h=|E(F[W])|.
# D=36-b+q+h. If h=0 then q<=8. If h>=2, the one-cover is
# unique, all rows use only its center, and q+h<=8. A single edge
# in W leaves globally isolated vertices. Thus b<=7 in all cases.
atlas7=[g for g in nx.graph_atlas_g() if len(g)==7 and g.size()<=7]
buckets=defaultdict(list)
for g in atlas7:
    for attachment in [None]+list(g):
        if g.size()+int(attachment is not None)>7:
            continue
        x=g.copy(); x.add_node(7)
        if attachment is not None:
            x.add_edge(attachment,7)
        key=tuple(sorted(dict(x.degree()).values()))
        if not any(nx.is_isomorphic(x,y) for y in buckets[key]):
            buckets[key].append(x)
shapes=[x for bucket in buckets.values() for x in bucket]
print("d=8 B shapes by b:",sorted(Counter(x.size() for x in shapes).items()),flush=True)

counts=defaultdict(Counter)
def check(f,h):
    n=len(f); s=n-10
    assert min(map(int.bit_count,f))>=1 and max(map(int.bit_count,f))==8
    assert sum(map(int.bit_count,f))//2>=37
    r=evaluate(f)
    counts[(h!=0,s)][r]+=1
    if r==2:
        certificates(f)
        raise SystemExit

def partitions(rows):
    if not rows:
        yield []
        return
    u,*tail=rows
    for blocks in partitions(tail):
        yield [1<<u]+blocks
        for j in range(len(blocks)):
            yield blocks[:j]+[blocks[j]|(1<<u)]+blocks[j+1:]

for x in shapes:
    b=x.size()
    # 0..7 = A, 8 = v, 9 onward = W.
    base=[(1<<8)|sum(1<<j for j in range(8) if i!=j and not x.has_edge(i,j))
          for i in range(8)]+[255]
    active=[i for i in range(8) if x.degree(i)>0]
    for q in range(len(active)+1):
        for chosen in it.combinations(active,q):
            if q>=max(5,b+1):
                for blocks in partitions(chosen):
                    if len(blocks)<5:
                        continue
                    f=base+blocks
                    for j,block in enumerate(blocks,9):
                        for i in chosen:
                            if block>>i&1:
                                f[i]|=1<<j
                    check(f,0)
            for h in range(max(4,b+1-q),9-q):
                # The h star leaves exhaust W outside its unique center.
                f=base+[sum(1<<i for i in chosen)|(((1<<h)-1)<<10)]+[1<<9]*h
                for i in chosen:
                    f[i]|=1<<9
                check(f,h)
print("d=8 counts: type s (already contains H, free but fails repair, saturated)")
for (star,s),c in sorted(counts.items()):
    print("star" if star else "empty",s,tuple(c[i] for i in range(3)))
print("d=8 total",tuple(sum(c[i] for c in counts.values()) for i in range(3)))
```
