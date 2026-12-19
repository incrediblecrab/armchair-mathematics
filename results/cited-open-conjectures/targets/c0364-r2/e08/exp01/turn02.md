```python
from pathlib import Path
import tempfile, subprocess, shutil, ctypes, time
from collections import Counter
import numpy as np

work = Path(tempfile.mkdtemp(prefix="ktt_m3_", dir=".")).resolve()
np.save("ktt_width4_m3_workdir.npy", str(work))
src = r"""
#include <algorithm>
#include <vector>
#include <cstdlib>
using namespace std;
namespace {
const int INF=100000000;
struct Search {
    int n,limit,found=0,nodes=0,status=0;
    const int *r;
    int m,*out;
    bool close(vector<int>& d) {
        for (;;) {
            bool changed=false;
            for(int t=0;t<m;t++) {
                const int *s=r+5*t;
                for(int i=0;i<2;i++) for(int j=2;j<4;j++) {
                    // h[o]-h[e] <= cap + h[other e]-h[other o].
                    int a=s[i],b=s[j],k=d[s[5-j]*n+s[1-i]];
                    if(k==INF) continue;
                    int z=k+s[4];
                    if(z<d[a*n+b]) {
                        if(d[b*n+a]!=INF && z+d[b*n+a]<0) return false;
                        d[a*n+b]=z; changed=true;
                    }
                }
            }
            // Also close any difference bound inserted by the branch.
            bool path=false;
            for(int k=0;k<n;k++) for(int i=0;i<n;i++) {
                int x=d[i*n+k];
                if(x==INF) continue;
                for(int j=0;j<n;j++) {
                    int y=d[k*n+j];
                    if(y!=INF && x+y<d[i*n+j]) {
                        if(i==j) return false;
                        d[i*n+j]=x+y; path=true;
                    }
                }
            }
            if(!changed && !path) return true;
        }
    }
    void dfs(vector<int> d) {
        if(status || found>=limit) return;
        if(++nodes>20000) {status=-2;return;}
        if(!close(d)) return;
        int a=-1,b=-1,w=INF;
        for(int i=0;i<n;i++) for(int j=0;j<i;j++){
            if(d[i*n+j]==INF || d[j*n+i]==INF) continue;
            int width=d[i*n+j]+d[j*n+i];
            if(width>0 && width<w) {a=i;b=j;w=width;}
        }
        if(a<0) {
            for(int i=1;i<n;i++) if(d[i*n]==INF || d[i]==INF) {status=-1;return;}
            for(int t=0;t<m;t++){
                const int*s=r+5*t;
                if(d[s[0]*n]+d[s[1]*n]-d[s[2]*n]-d[s[3]*n]>s[4]) return;
            }
            for(int i=0;i<n;i++) out[found*n+i]=d[i*n];
            ++found;return;
        }
        int lo=-d[b*n+a],hi=d[a*n+b];
        for(int x=lo;x<=hi && !status && found<limit;x++){
            d[a*n+b]=x;d[b*n+a]=-x;
            dfs(d);
        }
    }
};
}
extern "C" int solve(int n,int m,const int*r,int limit,int*out,int*nodes) {
    Search s; s.n=n;s.r=r;s.m=m;s.limit=limit;s.out=out;
    vector<int>d(n*n,INF);
    for(int i=0;i<n;i++)d[i*n+i]=0;
    s.dfs(d);*nodes=s.nodes;
    return s.status ? s.status : s.found;
}
"""
(work/"bounds.cpp").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler; use a Python bounds solver next turn."
subprocess.run([cc,"-O3","-std=c++11","-shared","-fPIC",str(work/"bounds.cpp"),
                "-o",str(work/"bounds.so")], check=True)

module = r'''
from collections import defaultdict
from pathlib import Path
import ctypes
import numpy as np
W=Path(str(np.load("ktt_width4_m3_workdir.npy")))
boxdata=np.load("ktt_width4_m3_boxes_v1.npz")
reps=boxdata["reps"]
big=int(boxdata["inf"])
lib=ctypes.CDLL(str(W/"bounds.so"))
ci=ctypes.c_int
ptr=ctypes.POINTER(ci)
lib.solve.argtypes=[ci,ci,ptr,ci,ptr,ptr]
lib.solve.restype=ci

def geometry(n):
    adj=defaultdict(list)
    def tri(a,b,c):
        for p,q,r in ((a,b,c),(b,c,a),(c,a,b)):
            adj[tuple(sorted((p,q)))].append(r)
    for i in range(n):
        for j in range(n-i):
            tri((i,j),(i+1,j),(i,j+1))
            if i+j+2<=n: tri((i+1,j),(i,j+1),(i+1,j+1))
    return [(e,tuple(sorted(v))) for e,v in sorted(adj.items()) if len(v)==2]

class Lift:
    def __init__(self,k):
        n=4*k
        coarse=geometry(4)
        assert np.array_equal([e for e,o in coarse],boxdata["edges"])
        slots={}
        for s,((a,b),_) in enumerate(coarse):
            line=[tuple((k-t)*x+t*y for x,y in zip(a,b)) for t in range(k+1)]
            for p,q in zip(line,line[1:]): slots[tuple(sorted((p,q)))]=s
        self.v=[(i,j) for i in range(1,n) for j in range(1,n-i)]
        vindex={v:j+1 for j,v in enumerate(self.v)}
        G=geometry(n)
        self.r=np.array([[vindex.get(p,0) for p in o+e] for e,o in G],dtype=np.int32)
        self.slot=np.array([slots.get(e,18) for e,o in G])
        assert all((self.slot==j).sum()==k for j in range(18))
        self.n=len(self.v)+1

    def search(self,u,limit=32):
        caps=np.append(u,0)[self.slot]
        rows=np.ascontiguousarray(np.column_stack((self.r,caps))[caps!=big],dtype=np.int32)
        out=np.zeros((limit,self.n),dtype=np.int32)
        nodes=ci()
        count=lib.solve(self.n,len(rows),rows.ctypes.data_as(ptr),limit,
                        out.ctypes.data_as(ptr),ctypes.byref(nodes))
        return count,nodes.value,out[:max(0,count)]

    def needs(self,X):
        a,b,c,d=self.r.T
        z=X[:,a]+X[:,b]-X[:,c]-X[:,d]
        assert not np.any(z[:,self.slot==18]>0)
        return np.maximum(0,np.column_stack([z[:,self.slot==s].max(axis=1)
                                             for s in range(18)]))
'''
(work/"lift.py").write_text(module)
exec(module)
t=time.monotonic()
L=Lift(2)
hist=Counter()
needs2={}
stats=[]
for i,u in enumerate(reps):
    c,nodes,X=L.search(u)
    hist[c]+=1
    stats.append((c,nodes))
    if 0<c<32:
        demands=L.needs(X)
        assert np.all(demands<=u) and len({tuple(x) for x in X})==c
        needs2[i]=demands
np.save(work/"stats2.npy",stats)
np.savez_compressed(work/"needs2.npz",**{str(i):v for i,v in needs2.items()})
print("rank-8 relaxation counts (-1 unresolved difference, -2 node limit):",sorted(hist.items()))
print("five-count representative IDs:",[i for i,(c,n) in enumerate(stats) if c==5][:60])
print("largest search tree:",max(n for c,n in stats),"elapsed seconds:",round(time.monotonic()-t,2))
```
