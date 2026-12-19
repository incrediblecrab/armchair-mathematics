```python
from pathlib import Path
import sys, shutil, subprocess, time, math
import numpy as np
root=Path("/tmp/ico49_ql04cq_g")
sys.path.insert(0,str(root))
import search as h

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=uint64_t;
using B=uint8_t;
const U ALL=(1ULL<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
int clr[35],inter[35][35],degree_[4][4];
U allow_[4][4][35];
void init(){
    static bool done=false; if(done)return; done=true;
    int n=0;
    for(int i=1;i<128;i++)if(pc(i)==3)clr[n++]=i;
    for(int lo=0;lo<=3;lo++)for(int hi=lo;hi<=3;hi++)for(int a=0;a<35;a++){
        for(int b=0;b<35;b++){
            int t=pc(clr[a]&clr[b]); inter[a][b]=t;
            if(t>=lo && t<=hi)allow_[lo][hi][a]|=1ULL<<b;
        }
        degree_[lo][hi]=pc(allow_[lo][hi][a]);
    }
}
struct Instance {
    int n,m; const B *edge,*lo,*hi;
    int ne[20]={},nb[20][20],ei[20][20],score[20]={},budget;
    B* out;
    bool put(U *d,int v,int c) {
        d[v]=1ULL<<c;
        for(int j=0;j<ne[v];j++){
            int w=nb[v][j],i=ei[v][j];
            d[w]&=allow_[lo[i]][hi[i]][c];
            if(!d[w])return false;
        }
        return true;
    }
    int dfs(U *d,unsigned left){
        if(!left){
            for(int i=0;i<n;i++)out[i]=clr[idx(d[i])];
            for(int i=0;i<m;i++){
                int t=pc(out[edge[2*i]]&out[edge[2*i+1]]);
                if(t<lo[i]||t>hi[i])__builtin_trap();
            }
            return 1;
        }
        if(--budget<0)return -1;
        int v=-1,z=100;
        for(unsigned l=left;l;l&=l-1){
            int w=idx(l),s=pc(d[w]);
            if(s<z || (s==z && score[w]>score[v])){z=s;v=w;}
        }
        for(U opts=d[v];opts;opts&=opts-1){
            U e[20]; std::copy(d,d+n,e);
            if(put(e,v,idx(opts))){
                int ans=dfs(e,left^(1u<<v));
                if(ans)return ans;
            }
        }
        return 0;
    }
    int solve(){
        int anchor=-1,minsz=36;
        for(int i=0;i<m;i++){
            int v=edge[2*i],w=edge[2*i+1],sz=degree_[lo[i]][hi[i]];
            if(sz<35){
                nb[v][ne[v]]=w;ei[v][ne[v]++]=i;
                nb[w][ne[w]]=v;ei[w][ne[w]++]=i;
                score[v]+=35-sz;score[w]+=35-sz;
            }
            if(sz<minsz){anchor=i;minsz=sz;}
        }
        int a=edge[2*anchor],b=edge[2*anchor+1];
        // Under a single palette permutation, any ordered pair of triples
        // is equivalent to our representative for its intersection size.
        for(int t=lo[anchor];t<=hi[anchor];t++){
            int c=0;while(inter[0][c]!=t)c++;
            U d[20];std::fill(d,d+n,ALL);
            if(put(d,a,0)&&put(d,b,c)){
                int ans=dfs(d,((1u<<n)-1)^(1u<<a)^(1u<<b));
                if(ans)return ans;
            }
        }
        return 0;
    }
};
extern "C" void batch(int n,int m,int rows,const B *edge,const B *lo,
                     const B *hi,int budget,B *out,int8_t *status){
    init();
    for(int i=0;i<rows;i++){
        Instance q{};q.n=n;q.m=m;q.edge=edge;q.lo=lo+m*i;q.hi=hi+m*i;
        q.budget=budget;q.out=out+n*i;status[i]=q.solve();
    }
}
'''
(root/"color.cpp").write_text(cpp)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc,"A C++ compiler is needed for this batch implementation"
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(root/"color.cpp"),"-o",str(root/"color.so")],check=True)
py=r'''
import ctypes as ct
from pathlib import Path
import numpy as np
root=Path(__file__).parent
bat=ct.CDLL(str(root/"color.so")).batch
ar=np.ctypeslib.ndpointer(dtype=np.uint8,flags="C_CONTIGUOUS")
bat.argtypes=[ct.c_int]*3+[ar]*3+[ct.c_int,ar,np.ctypeslib.ndpointer(dtype=np.int8,flags="C_CONTIGUOUS")]
bat.restype=None
pop=np.array([i.bit_count() for i in range(128)],np.uint8)
def solve(n,edges,lo,hi,budget=15000):
    edges,lo,hi=[np.ascontiguousarray(x,dtype=np.uint8) for x in (edges,lo,hi)]
    assert lo.shape==hi.shape and lo.shape[1]==len(edges) and np.all(lo<=hi) and np.all(hi<=3)
    y=np.zeros((len(lo),n),np.uint8); status=np.zeros(len(lo),np.int8)
    bat(n,len(edges),len(lo),edges,lo,hi,budget,y,status)
    ok=status==1
    assert np.all(pop[y[ok]]==3)
    t=pop[y[ok][:,edges[:,0]]&y[ok][:,edges[:,1]]]
    assert np.all(t>=lo[ok]) and np.all(t<=hi[ok])
    return status,y
def bounds(L):
    L=np.asarray(L,dtype=np.int16)
    return (np.where(L%2,0,np.maximum(0,3-L//2)).astype(np.uint8),
            np.where(L%2,np.minimum(3,L//2),3).astype(np.uint8))
'''
(root/"csp.py").write_text(py)
import csp
def read(file):
    return np.fromfile(file,dtype=np.uint8).reshape(-1,30)
def labeled(A,s):
    if not len(A): return 0
    stab=np.ones(len(A),int)
    for p in h.stabilizer(s): stab+=np.all(A==A[:,p],axis=1)
    assert np.all(120%stab==0)
    return int((120//stab).sum())
tot=np.zeros(6,np.int64); fails=[]
start=time.monotonic()
for s,orb in h.freps(4):
    fn=root/("four_"+"_".join(map(str,s))+".bin")
    raw,cl,num,orbit=map(int,fn.with_suffix(".counts").read_text().split())
    A=read(fn)
    assert len(A)==num and orb==orbit
    status,y=csp.solve(12,h.E,*csp.bounds(A),budget=2000)
    fails.extend(A[status!=1].tolist())
    tot+=np.array([raw*orb,cl,labeled(A,s),num,(status==1).sum(),(status==0).sum()],int)
print("four-square totals: labeled, classes, eligible labeled, eligible classes, verified (7:3), CSP-proven no (7:3)",tot.tolist(),"seconds",round(time.monotonic()-start,2),flush=True)
np.array(fails,np.uint8).tofile(root/"four_fails.bin")
print("four-square CSP residual",len(fails),flush=True)
s,orb=h.freps(2)[0]
print("two-square enumeration",h.enumerate_rep(s,orb),flush=True)
A=read(root/"four_0_1.bin")
print("two-square eligible labeled",labeled(A,s),"corners",h.F[:2],"boundary edge indices",h.FE[:2],flush=True)
print("two-square seed",[(list(map(int,np.flatnonzero(np.frombuffer(k,np.uint8)==2))),list(map(int,np.flatnonzero(np.frombuffer(k,np.uint8)==7))),m) for k,m in h.seed_reps(1).items()])
```
