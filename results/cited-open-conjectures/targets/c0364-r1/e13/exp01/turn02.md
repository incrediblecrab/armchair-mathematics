```python
from pathlib import Path
import pickle, sys, time, subprocess, shutil, ctypes
work = Path("/home/runner/work/_temp/w/conjribbon_8huwymqw")
sys.path.insert(0,str(work))
from engine import *
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
(work/"closure.cpp").write_text(r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
struct SCC {
    vector<vector<int>> adj;
    vector<int> num,low,stack,comp;
    int tick=0,count=0;
    explicit SCC(int n):adj(n),num(n),low(n),comp(n,-1){}
    void visit(int x){
        num[x]=low[x]=++tick; stack.push_back(x);
        for(int y:adj[x]){
            if(!num[y]){visit(y);low[x]=min(low[x],low[y]);}
            else if(comp[y]<0) low[x]=min(low[x],num[y]);
        }
        if(low[x]==num[x]){
            for(;;){int y=stack.back();stack.pop_back();comp[y]=count;if(y==x)break;}
            ++count;
        }
    }
};
extern "C" int cert(int p,int m,int nodes,const int *arc,const int *coords,
                    const uint8_t *tight,uint8_t *forced){
    fill(forced,forced+m,0);
    for(;;){
        SCC g(nodes);
        for(int i=0;i<m;i++)if(tight[i])for(int j=0;j<4;j++){
            int x=arc[8*i+2*j],y=arc[8*i+2*j+1];
            g.adj[x].push_back(y);
            if(forced[i])g.adj[y].push_back(x);
        }
        for(int i=0;i<nodes;i++)if(!g.num[i])g.visit(i);
        bool changed=false;
        for(int i=0;i<m;i++)if(tight[i]&&!forced[i])for(int j=0;j<4;j++)
            if(g.comp[arc[8*i+2*j]]==g.comp[arc[8*i+2*j+1]]){
                forced[i]=1;changed=true;break;
            }
        if(!changed)break;
    }
    int w=(p+63)/64,rank=0;
    vector<uint64_t> piv(p*w), row(w);
    for(int i=0;i<m;i++)if(forced[i]){
        fill(row.begin(),row.end(),0);
        for(int j=0;j<4;j++){int k=coords[4*i+j];if(k>=0)row[k/64]^=uint64_t(1)<<(k%64);}
        for(int j=w-1;j>=0;j--)while(row[j]){
            int k=64*j+63-__builtin_clzll(row[j]);
            uint64_t *v=piv.data()+k*w;
            if(!v[j]){copy(row.begin(),row.begin()+j+1,v);rank++;goto next;}
            for(int t=0;t<=j;t++)row[t]^=v[t];
        }
        next:;
    }
    return p-rank;
}
''')
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(work/"closure.cpp"),"-o",str(work/"closure.so")],check=True)
(work/"fast.py").write_text(r'''
from engine import *
import ctypes
from pathlib import Path
lib=ctypes.CDLL(str(Path(__file__).with_name("closure.so")))
P32=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
P8=np.ctypeslib.ndpointer(dtype=np.uint8,flags="C_CONTIGUOUS")
lib.cert.argtypes=[ctypes.c_int]*3+[P32,P32,P8,P8]
lib.cert.restype=ctypes.c_int

@lru_cache(None)
def arcdata(n):
    Q,internal,R=hive_system(n)
    ix={v:i for i,v in enumerate(internal)}
    ixnode=lambda v:ix.get(v,-1)
    names={(-1,-1):0}
    def edge(a,b):
        x,y=ixnode(a),ixnode(b)
        return names.setdefault((x,y),len(names))
    coords=[];arcs=[]
    for row in Q:
        a,b=np.flatnonzero(row==1)
        c,d=np.flatnonzero(row==-1)
        coords.append([ixnode(t) for t in (a,b,c,d)])
        # g(a,c)-g(d,b) and g(a,d)-g(c,b) are both this slack,
        # where g(u,v)=v_u-v_v. Include the negated edge forms too.
        arcs.append([edge(d,b),edge(a,c),edge(c,a),edge(b,d),
                     edge(c,b),edge(a,d),edge(d,a),edge(b,c)])
    return len(names),np.array(arcs,dtype=np.int32),np.array(coords,dtype=np.int32)

def quick(B,ws):
    n=len(B[2])
    Q,internal,R=hive_system(n)
    H=np.array([hive(B,w) for w in ws])
    sl=H@Q.T
    tight=(sl[0]==0).astype(np.uint8)
    nodes,arcs,coords=arcdata(n)
    forced=np.zeros_like(tight)
    ub=lib.cert(len(internal),len(tight),nodes,arcs,coords,tight,forced)
    u=H[1]-H[0]; v=H[2]-H[0]
    k=np.flatnonzero(u)[0]
    lb=1+int(np.any(u[k]*v!=v[k]*u))
    assert ub>=lb and np.all(sl[:,forced!=0]==0)
    if ub==lb:
        # The integer differences span the hull. Their sum opens every
        # row not common to all three; SCCs certified a matching upper bound.
        common=np.all(sl==0,axis=0)
        return (lb,int(np.sum(np.all(sl[:,~common]>0,axis=1)))),True
    return classify(B,ws),False
''')
from fast import quick
records=pickle.loads((work/"catalog.pkl").read_bytes())
res=pickle.loads((work/"results.pkl").read_bytes())
start=time.monotonic()
for area in range(20,25):
    if area not in records:
        groups={}
        for extra in compositions(area-18,9):
            rows=tuple(x+2 for x in extra)
            triples=catalog(rows)
            if triples: groups[rows]=triples
        records[area]=groups
        (work/"catalog.pkl").write_bytes(pickle.dumps(records))
    hist=Counter()
    for rows,triples in records[area].items():
        L,_,N=triples[0]
        rows_t=tuple(y-x for x,y in zip(L+(0,)*(len(N)-len(L)),N))
        target=ribbon_dp(rows_t,True)
        assert set(target)=={B[1] for B in triples}
        for B in triples:
            key,fast=quick(B,target[B[1]])
            if B in res: assert key==res[B]
            res[B]=key
            hist[key,fast]+=1
            if key[0]>=3 or key[0]==2 and key[1]:
                (work/"hit.pkl").write_bytes(pickle.dumps((B,target[B[1]])))
                raise SystemExit
        if time.monotonic()-start>200: break
    (work/"results.pkl").write_bytes(pickle.dumps(res))
    print("rank area, total candidates, certified ((dimension,I),SCC suffices), elapsed:",
          area-8,area,sum(map(len,records[area].values())),sorted(hist.items()),round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>200: break
```
