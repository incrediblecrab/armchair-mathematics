```python
from itertools import combinations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
from hashlib import sha256
import shutil, subprocess

# Compute the exact one-vertex attachment masks for the 13 surviving
# H's, allowing EVERY order of H, not just its printed witness order.
# Enumerate H orders by insertion, quotienting only genuine H twins.
# For fixed H order and insertion gap, every AP6 through the new vertex
# forbids one contact or one pair. Enumerate the maximal allowed masks
# as cliques, then close downward and undo the twin quotient.
reps=(0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
      0x55295ebbc15c780,0x214d296d7a16a740)
cases=[(3,(1792,2074,0,0,0)),(0,(3088,645,0,0,0)),
       (1,(3328,27,0,0,0)),(1,(3328,538,0,0,0)),
       (2,(3328,538,0,0,0))]+[(3,(1792,2074,0,0,z)) for z in (1,2,32,256,512,2048)]+[
       (3,(1792,2075,0,0,0)),(3,(1792,2106,0,0,0))]
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=unsigned;
const U ALL=(1u<<18)-1;
U B[18],tw[18],low[20],gapm[20][20],canon[1<<18];
unsigned char good[1<<18];
array<int,18> seq;
int buildord[18],sid,eh;
long long visits[19],orders=0;
double timelimit;
auto started=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
int pop(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
bool blue(int i,int j){return (B[i]&bit(j))!=0;}
void bk(U X,U P,U Q,const U *adj){
    if(!P){if(!Q)good[canon[X]]=1; return;}
    U Z=P|Q; int pivot=idx(Z), best=-1;
    while(Z){int v=idx(Z);Z&=Z-1;int d=pop(adj[v]&P);
        if(d>best){best=d;pivot=v;}}
    U todo=P&~adj[pivot];
    while(todo){U v=todo&-todo;todo-=v;int i=idx(v);
        bk(X|v,P&adj[i],Q&adj[i],adj);
        P^=v;Q|=v;}
}
void project(){
    ++orders;
    U forbid[18][18]={};
    for(int A=0;A<14;++A){int a=seq[A];
    for(int C=A+1;C<15;++C){int b=seq[C];
    for(int D=C+1;D<16;++D){int c=seq[D];
    for(int F=D+1;F<17;++F){int d=seq[F];
        bool cd=blue(c,d),bc=blue(b,c),bd=blue(b,d),ad=blue(a,d);
    for(int H=F+1;H<18;++H){int e=seq[H];
        bool ae=blue(a,e),be=blue(b,e),ce=blue(c,e);
        if(ae && ad && bd && bc)forbid[e][e]|=gapm[0][A];
        if(ae && bd && bc)forbid[e][d]|=gapm[A+1][C];
        if(ae && be && bd)forbid[c][d]|=gapm[C+1][D];
        if(ae && be && bd && cd)forbid[c][c]|=gapm[D+1][F];
        if(ae && be && cd)forbid[b][c]|=gapm[F+1][H];
        if(be && ce && cd)forbid[a][b]|=gapm[H+1][18];
    }}}}}
    for(int i=0;i<18;i++)for(int j=0;j<i;j++)
        forbid[i][j]=forbid[j][i]=forbid[i][j]|forbid[j][i];
    for(int g=0;g<=18;g++){
        U allow=0,adj[18]={},z=bit(g);
        for(int i=0;i<18;i++)if(!(forbid[i][i]&z))allow|=bit(i);
        for(U x=allow;x;x&=x-1){int i=idx(x);
            for(U y=allow&~low[i+1];y;y&=y-1){int j=idx(y);
                if(!(forbid[i][j]&z)){adj[i]|=bit(j);adj[j]|=bit(i);}}}
        bk(0,allow,0,adj);
    }
}
U belowmax(U x){return x?low[31-__builtin_clz(x)]:0;}
void rec(int n){
    if(((++visits[n])&2047)==0 && elapsed()>timelimit){
        printf("INCOMPLETE %d %lld\n",sid,orders);fflush(stdout);exit(0);}
    if(n==18){project();return;}
    int v=buildord[n],lo=0,hi=n;
    U old[18]={},right[20]={},four[20]={},contact=0;
    for(int i=0;i<n;i++){
        int a=seq[i];
        if(blue(a,v))contact|=bit(i);
        if(tw[v]&bit(a)){if(a<v)lo=max(lo,i+1);else hi=min(hi,i);}
        U x=0;
        for(int j=0;j<i;j++)if(blue(a,seq[j]))x|=bit(j);
        old[i]=x;
        right[i+1]=right[i]|x;
        four[i+1]=four[i]|(x&belowmax(x&right[i]));
    }
    for(int gap=lo;gap<=hi;gap++){
        U l=low[gap],b=contact&l,r=right[gap],f=four[gap],q=bit(gap);
        if(f&(b&(b-1)))continue;
        f|=b&belowmax(b&r);r|=b;
        bool ok=true;
        for(int i=gap;i<n;i++){
            b=(old[i]&l)|((old[i]&~l)<<1)|((contact&bit(i))?q:0);
            if(f&(b&(b-1))){ok=false;break;}
            f|=b&belowmax(b&r);r|=b;
        }
        if(!ok)continue;
        for(int i=n;i>gap;i--)seq[i]=seq[i-1];
        seq[gap]=v;rec(n+1);
        for(int i=gap;i<n;i++)seq[i]=seq[i+1];
    }
}
int main(int argc,char**argv){
    timelimit=atof(argv[1]);
    for(int i=0;i<20;i++)low[i]=bit(i)-1;
    for(int a=0;a<19;a++)for(int b=a;b<19;b++)gapm[a][b]=low[b+1]^low[a];
    while(scanf("%d%d",&sid,&eh)==2){
        for(int i=0;i<18;i++)if(scanf("%u",&B[i])!=1)return 2;
        for(int i=0;i<18;i++)if(scanf("%d",&buildord[i])!=1)return 2;
        U classes=0;
        for(int i=0;i<18;i++){
            tw[i]=0;
            for(int j=0;j<18;j++)if(!((B[i]^B[j])&~(bit(i)|bit(j))))tw[i]|=bit(j);
            if(idx(tw[i])==i)classes|=bit(i);
        }
        for(U m=0;m<=ALL;m++){
            U z=0;
            for(U l=classes;l;l&=l-1){U c=tw[idx(l)];int sz=pop(c&m);
                for(int h=0;h<sz;h++){z|=c&-c;c&=c-1;}}
            canon[m]=z;
        }
        memset(visits,0,sizeof(visits));memset(good,0,sizeof(good));orders=0;
        rec(0);
        for(U m=0;m<=ALL;m++)good[m]=good[canon[m]];
        for(int i=0;i<18;i++)for(U m=0;m<=ALL;m++)if(!(m&bit(i)))good[m]|=good[m|bit(i)];
        char name[64];snprintf(name,sizeof(name),"good%d.bin",sid);
        FILE* file=fopen(name,"wb");if(!file)return 3;
        if(fwrite(good,1,sizeof(good),file)!=sizeof(good))return 3;
        fclose(file);
        printf("COMPLETE %d H-orders %lld insertion_nodes",sid,orders);
        for(int i=12;i<=18;i++)printf(" %lld",visits[i]);
        printf(" seconds %.2f\n",elapsed());fflush(stdout);
    }
}
'''
def mask(it): return sum(1<<x for x in it)
def vertices(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def mk(k,X):
    R=[0]*18
    def add(a,b):
        R[a]|=1<<b; R[b]|=1<<a
    for h,(a,b) in enumerate(combinations(range(12),2)):
        if reps[k]>>h&1: add(a,b)
    for a in range(12):
        add(a,12)
        for j,m in enumerate(X):
            if not (m>>a&1): add(a,13+j)
    add(13,14)
    B=[((1<<18)-1)^r^(1<<i) for i,r in enumerate(R)]
    # For prefix pruning, grow a dense blue subset first. The recursion
    # considers every insertion gap, so its vertex arrival order is arbitrary.
    o=[]
    for group in (range(12),range(12,18)):
        left=set(group)
        while left:
            use=max(left,key=lambda i:((B[i]&mask(o)).bit_count(),B[i].bit_count(),-i))
            o.append(use);left.remove(use)
    return R,B,o
def analyze(i,tab,R,B):
    e=sum(x.bit_count() for x in B)//2
    hist=Counter(m.bit_count() for m,x in enumerate(tab) if x)
    assert max(hist)<=66-e and hist[0]==1
    maximal=[m for m,x in enumerate(tab) if x and all(not tab[m|1<<j] for j in range(18) if not m>>j&1)]
    twin=[mask(j for j in range(18) if not (B[i]^B[j])&~(1<<i|1<<j)) for i in range(18)]
    groups=sorted(set(twin))
    def canonical(m):
        return sum(mask(tuple(vertices(gr))[:(m&gr).bit_count()]) for gr in groups)
    compact=sorted({canonical(m) for m in maximal})
    assert all(tab[m^(1<<j)] for m,x in enumerate(tab) if x for j in vertices(m))
    # Independent inexpensive verification on one contact: deletion of
    # TRUE sets must not already create a blue K6. Also verify the cap
    # on every H subset plus the new vertex for all maximal masks.
    K5=[mask(q) for q in combinations(range(18),5)
        if all(B[a]>>b&1 for a,b in combinations(q,2))]
    assert not any(m&q==q for m in maximal for q in K5)
    print("H",i,"blue",e,"exact allowed contact counts",dict(sorted(hist.items())),
          "maximal masks labelled/twin-orbits",len(maximal),len(compact),
          "digest",sha256(tab).hexdigest()[:20],flush=True)
    if i==0:
        print("H58 maximal contact masks modulo twins (hex):",
              [hex(m) for m in compact] if len(compact)<=500 else compact[:10],flush=True)
    # A red pair of P vertices must contact every red triangle of H.
    # Exact feasibility by contact degrees, using a downward zeta
    # transform to avoid a quadratic sweep through masks.
    import numpy as np
    M=1<<18
    ar=np.arange(M,dtype=np.uint32)
    weights=np.fromiter((m.bit_count() for m in range(M)),dtype=np.uint8,count=M)
    valid=np.frombuffer(tab,dtype=np.uint8).astype(bool)
    tris=[mask(q) for q in combinations(range(18),3)
          if all(R[a]>>b&1 for a,b in combinations(q,2))]
    covers=np.ones(M,dtype=bool)
    for q in tris: covers &= (ar&q)!=0
    # Only small minimal transversals need testing: any Y+Z hitting
    # all triangles contains one, and Y,Z can first be shrunk to cover it.
    mc=covers.copy()
    for j in range(18):
        view=mc.reshape(-1,2,1<<j)
        view[:,1,:] &= ~covers.reshape(-1,2,1<<j)[:,0,:]
    mins=ar[mc]
    possible=set()
    up=[]
    for d in range(max(hist)+1):
        poss=valid&(weights==d)
        for j in range(18):
            v=poss.reshape(-1,2,1<<j)
            v[:,0,:]|=v[:,1,:]
        up.append(poss)
    # For each transversal split into disjoint pieces; attainable
    # maximal sizes on each side suffice because the family is hereditary.
    maxw=np.zeros(M,dtype=np.int8)-1
    for d,arr in enumerate(up): maxw[arr]=d
    for q_ in mins:
        q=int(q_)
        if q.bit_count()>2*max(hist): continue
        x=q
        while True:
            d,f=int(maxw[x]),int(maxw[q^x])
            if d>=0 and f>=0:
                for a in range(x.bit_count(),d+1):
                    for b in range((q^x).bit_count(),f+1): possible.add((a,b))
            if not x:break
            x=(x-1)&q
    print("H",i,"red-pair possible contacts: min total",
          min((a+b for a,b in possible),default=None),
          "small feasible degree pairs:",sorted((a,b) for a,b in possible if a<=b and a+b<=8),
          flush=True)

compiler=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler is None:
    print("Native compiler unavailable; no attachment catalogue computed.")
else:
    with TemporaryDirectory() as sd:
        root=Path(sd)
        (root/"proj.cpp").write_text(cpp)
        subprocess.run([compiler,"-std=c++17","-O3","proj.cpp","-o","proj"],cwd=sd,check=True)
        data=[mk(k,X) for k,X in cases]
        inp="\n".join(" ".join(map(str,[i,sum(r.bit_count() for r in B)//2,*B,*o]))
                      for i,(R,B,o) in enumerate(data))
        run=subprocess.run([str(root/"proj"),"218"],input=inp,text=True,cwd=sd,
                           stdout=subprocess.PIPE,timeout=240)
        print(run.stdout,flush=True)
        run.check_returncode()
        for i,(R,B,o) in enumerate(data):
            file=root/f"good{i}.bin"
            if file.exists(): analyze(i,file.read_bytes(),R,B)
```
