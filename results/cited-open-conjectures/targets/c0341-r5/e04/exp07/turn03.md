```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes, shutil, subprocess, time
import numpy as np

# Mark one facial 9-cycle. Outer branch vertices are 0,...,r-1 in order;
# inner vertex r+i is the matched cube vertex or the opposite octahedron vertex.
def core(r):
    outer = [(i,(i+1)%r) for i in range(r)]
    spokes = [(i,r+j) for i in range(r) for j in range(r)
              if (i==j if r==4 else i!=j)]
    inner = [(r+i,r+(i+1)%r) for i in range(r)]
    return outer,spokes,inner

def cycles(n,edges):
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(edges):
        adj[u].append((v,j)); adj[v].append((u,j))
    out=[]
    def visit(path,ids):
        for v,j in adj[path[-1]]:
            if v==path[0] and len(path)>=3 and path[1]<path[-1]:
                out.append(tuple(ids+[j]))
            elif v>path[0] and v not in path:
                visit(path+[v],ids+[j])
    for u in range(n): visit([u],[])
    return out

@lru_cache(None)
def additions(offsets,d):
    return tuple(sum(1<<j for j in js) for js in combinations_with_replacement(offsets,d))

@lru_cache(1024)
def minimal(n,ineq):
    # Vector entries are increments of two edges, packed in nibbles.
    # After adding each inequality retain the exact coordinatewise antichain.
    guard=sum(8<<(4*j) for j in range(n))
    sol=[0]
    for mask,d in ineq:
        shifts=tuple(4*j for j in range(n) if mask>>j&1)
        keep=[]; fresh=set()
        for v in sol:
            need=d-sum((v>>j)&7 for j in shifts)
            if need<=0: keep.append(v)
            else: fresh.update(v+a for a in additions(shifts,need))
        for v in sorted(fresh):
            if not any(((guard+v-u)&guard)==guard for u in keep):
                keep.append(v)
        sol=keep
    return tuple(sol)

def lengths(r,rim,cs,n):
    cycledata=[(sum(rim[j] for j in c if j<r), tuple(j-r for j in c if j>=r),
                sum(1<<(j-r) for j in c if j>=r)) for c in cs]
    for base in product((1,2),repeat=n):
        raw={}
        for fixed,ix,mask in cycledata:
            s=fixed+sum(base[j] for j in ix)
            if s%2 and s<9: raw[mask]=max(raw.get(mask,0),(9-s)//2)
        assert 0 not in raw
        iq=[]
        for m,d in sorted(raw.items(),key=lambda z:(z[0].bit_count(),-z[1],z[0])):
            if not any((a&m)==a and b>=d for a,b in iq):
                iq.append((m,d))
        for x in minimal(n,tuple(iq)):
            yield tuple(base[j]+2*((x>>(4*j))&7) for j in range(n))

def dihedral(x):
    return [tuple(x[(a+s*i)%len(x)] for i in range(len(x)))
            for a in range(len(x)) for s in (-1,1)]
def rimlengths(r):
    for cuts in combinations(range(1,9),r-1):
        p=(0,)+cuts+(9,)
        x=tuple(b-a for a,b in zip(p,p[1:]))
        if x==min(dihedral(x)): yield x

# All 9-rim (7:3) colorings modulo palette permutations, encoded by their
# unique size-three color trace. The six other colors each miss one edge.
ind=lambda m:not (m&((m<<1)|(m>>8)))
T=[m for m in range(512) if ind(m) and m.bit_count()==3]
def misses(m):
    return [j for j in range(9) if not (m & ((1<<j)|(1<<((j+1)%9))))]
fours={misses(m)[0]:m for m in range(512) if ind(m) and m.bit_count()==4}
K=[a for a in range(128) if a.bit_count()==3]
def template(t):
    ms=[t]+[fours[j] for j in range(9) if j not in misses(t)]
    vals=[sum(1<<i for i,m in enumerate(ms) if m>>j&1) for j in range(9)]
    assert len(ms)==7 and all(a in K and not a&vals[(j+1)%9] for j,a in enumerate(vals))
    return [K.index(a) for a in vals]
templates=[template(t) for t in T]
assert len(T)==30
FULL=(1<<len(T))-1

# Small exact finite-domain solver. R[d][a] is obtained by d steps of
# disjointness on the 35 triples, so tests the original path definition.
src=r'''
#include <cstdint>
using U=uint64_t;
static U R[9][35];
static bool dfs(int r, unsigned todo, const U *dom, const uint8_t *inner){
    if (!todo) return true;
    int p=-1,small=100;
    for (int i=0;i<r;i++) if (todo>>i&1){
        int n=__builtin_popcountll(dom[i]);
        if (!n) return false;
        if(n<small){small=n;p=i;}
    }
    todo ^= 1u<<p;
    if (!todo) return true;
    int l=(p+r-1)%r,h=(p+1)%r;
    for(U q=dom[p];q;q&=q-1){
        int a=__builtin_ctzll(q);
        U d[4]={}; for(int i=0;i<r;i++) d[i]=dom[i];
        d[l]&=R[inner[l]][a]; d[h]&=R[inner[p]][a];
        if(dfs(r,todo,d,inner)) return true;
    }
    return false;
}
extern "C" void batch(int r,int ns,int nv,int nt,const uint8_t *su,
        const uint8_t *sv,const uint8_t *boundary,const uint8_t *vec,uint32_t *res){
    int K[35],k=0;
    for(int a=0;a<128;a++) if(__builtin_popcount((unsigned)a)==3) K[k++]=a;
    for(int a=0;a<35;a++){
        R[0][a]=U(1)<<a; R[1][a]=0;
        for(int b=0;b<35;b++) if(!(K[a]&K[b])) R[1][a]|=U(1)<<b;
    }
    for(int d=2;d<=8;d++) for(int a=0;a<35;a++){
        U z=0;
        for(U q=R[d-1][a];q;q&=q-1) z|=R[1][__builtin_ctzll(q)];
        R[d][a]=z;
    }
    for(int v=0;v<nv;v++){
        const uint8_t *w=vec+v*(ns+r);
        uint32_t mask=0;
        for(int t=0;t<nt;t++){
            U d[4]; for(int i=0;i<r;i++) d[i]=(U(1)<<35)-1;
            for(int j=0;j<ns;j++) d[sv[j]]&=R[w[j]][boundary[t*r+su[j]]];
            if(dfs(r,(1u<<r)-1,d,w+ns)) mask|=1u<<t;
        }
        res[v]=mask;
    }
}
'''
alltypes={}
start=time.monotonic()
with TemporaryDirectory() as td:
    so=str(Path(td)/"trace.so")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++11","-O3",
                    "-shared","-fPIC","-o",so,"-"],input=src,text=True,check=True)
    fn=ctypes.CDLL(so).batch
    fn.argtypes=[ctypes.c_int]*4+[ctypes.c_void_p]*5; fn.restype=None
    for name,r in [('cube',4),('oct',3)]:
        outer,spokes,inner=core(r)
        cs=cycles(2*r,outer+spokes+inner)
        ns=len(spokes); n=ns+r
        su=np.array([i for i,j in spokes],dtype='uint8')
        sv=np.array([j-r for i,j in spokes],dtype='uint8')
        counts=Counter()
        for rim in rimlengths(r):
            vec=np.asarray(list(lengths(r,rim,cs,n)),dtype='uint8')
            assert vec.ndim==2 and vec.shape[1]==n and 1<=vec.min()<=vec.max()<=8
            stops=np.cumsum((0,)+rim[:-1])
            bd=np.ascontiguousarray(np.array(templates,dtype='uint8')[:,stops])
            result=np.zeros(len(vec),dtype='uint32')
            fn(r,ns,len(vec),len(T),*(a.ctypes.data for a in (su,sv,bd,vec,result)))
            vals,first,num=np.unique(result,return_index=True,return_counts=True)
            for a,i,c in zip(vals,first,num):
                a=int(a); counts[a.bit_count()]+=int(c)
                alltypes.setdefault(a,(name,rim,tuple(map(int,vec[i]))))
            print(name,rim,"minimal vectors",len(vec),"partial domains",
                  int(np.count_nonzero(result!=FULL)),"min extensions",min(int(x).bit_count() for x in vals),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
        print(name,"histogram by number of extendable precolorings",sorted(counts.items()),flush=True)
perms=[[T.index(sum(1<<p[i] for i in range(9) if t>>i&1)) for t in T]
       for p in dihedral(tuple(range(9)))]
def transforms(a):
    return [sum(1<<p[i] for i in range(30) if a>>i&1) for p in perms]
orient={b for a in alltypes for b in transforms(a)}
mins=[a for a in sorted(orient,key=int.bit_count) if not any(b!=a and b&a==b for b in orient)]
print("oriented domains",len(orient),"inclusion-minimal",Counter(a.bit_count() for a in mins),
      "T bit order",T)
seen=set()
for a in mins:
    if a not in seen:
        orbit=set(transforms(a)); seen.update(orbit)
        orig=next(b for b in alltypes if b in orbit)
        print("minimal representative",hex(orig),"disk",alltypes[orig],flush=True)
```
