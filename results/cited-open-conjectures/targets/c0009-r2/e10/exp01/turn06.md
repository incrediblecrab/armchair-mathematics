```python
import hashlib
import itertools as it
import json
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

# For a partial order with a hole, propagate UPPER bounds from the outside
# inward. At interval (i,j), i left and j right vertices have been removed.
# If its endpoints are red, the right-start cap also bounds the left-start
# rank after deleting the right endpoint, with a penalty of one, and vice
# versa. Compare these caps with multiset lower bounds and with exact ranks
# on the already ordered parts. This search does not prescribe clique blocks.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using B=unsigned char;
using Row=std::array<B,12>;
using U=unsigned long long;
static int s,K,n,red[12],w[12],rem[12],rad[12],P,seq[32];
static std::vector<Row> f;
static U nodes,leaves,depth[33];
static int order[12],ms;
static std::chrono::steady_clock::time_point deadline;

static void bounds(){
    f.assign(P,Row{});int a[12]={},num=0;
    for(int id=1;id<P;id++){
        for(int j=0;j<s;j++){
            if(a[j]<w[j]){++a[j];++num;break;}
            num-=a[j];a[j]=0;
        }
        Row&v=f[id];v.fill(K+1);
        int active[12],cnt=0;const Row*d[12];
        for(int x=0;x<s;x++)if(a[x]){active[cnt++]=x;d[x]=&f[id-rad[x]];}
        if(num==1){v[active[0]]=1;continue;}
        int blue=0;
        for(int i=0;i<cnt;i++)for(int j=0;j<i;j++){
            int x=active[i],y=active[j];if(!(red[x]>>y&1))blue+=a[x]*a[y];
        }
        if(num>K && 2*blue<(num-K)*(num-K+1))continue;
        Row fl{};
        for(int i=0;i<cnt;i++){
            int x=active[i];bool any=false;
            for(int j=0;j<cnt;j++){
                int y=active[j];if(y==x&&a[x]==1)continue;
                int t=(*d[x])[y];any|=t<=K;fl[y]=std::max<int>(fl[y],t);
            }
            if(!any)goto end;
        }
        for(int i=0;i<cnt;i++)for(int j=0;j<=i;j++){
            int x=active[i],y=active[j];
            if((x==y&&a[x]<2)||fl[x]>K||fl[y]>K)continue;
            int r=(*d[y])[x],l=(*d[x])[y];
            if(red[x]>>y&1){int t=r;r=std::max(r,l+1);l=std::max(l,t+1);}
            if(std::max(l,r)>K)continue;
            v[x]=std::min<int>(v[x],std::max<int>(r,fl[x]));
            v[y]=std::min<int>(v[y],std::max<int>(l,fl[y]));
        }
        end:;
    }
}
struct Flank{
    int p[33]{},sub[34]{};
    B first[33][33]{},last[33][33]{};
    // cap[i][j] bounds a traversal starting at this flank's i-th vertex
    // when the other flank's first j outside vertices have been removed.
    int cap[33][34]{};
    bool append(int a,int x){
        p[a]=x;sub[a+1]=sub[a]+rad[x];
        first[a][a]=last[a][a]=1;
        for(int i=a-1;i>=0;i--){
            int r=first[i][a-1],l=last[i+1][a];
            if(red[p[i]]>>x&1){int t=r;r=std::max(r,l+1);l=std::max(l,t+1);}
            if(std::max(l,r)>K)return false;
            first[i][a]=r;last[i][a]=l;
        }
        return true;
    }
};
static Flank L,R;
static bool extend(Flank&A,int a,Flank&D,int b,int x){
    if(!A.append(a,x))return false;
    A.cap[a][0]=K;
    for(int j=0;j<b;j++){
        int id=P-1-A.sub[a]-D.sub[j],y=D.p[j];
        int t=A.cap[a][j],u=D.cap[j][a];
        if(f[id][x]>t||f[id][y]>u)return false;
        int redxy=red[x]>>y&1;
        int nt=redxy?std::min(t,u-1):t;
        int nu=redxy?std::min(u,t-1):u;
        A.cap[a][j+1]=nt;D.cap[j][a+1]=nu;
        if(f[id-rad[x]][y]>nu||D.first[j][b-1]>nu)return false;
    }
    for(int i=0;i<=a;i++){
        int id=P-1-A.sub[i]-D.sub[b];
        if(f[id][A.p[i]]>A.cap[i][b]||A.first[i][a]>A.cap[i][b])return false;
    }
    return true;
}
static bool dfs(int a,int b){
    nodes++;depth[a+b]++;
    if((nodes&32767)==0&&std::chrono::steady_clock::now()>=deadline)throw 1;
    if(a+b==n){
        leaves++;
        for(int i=0;i<a;i++)seq[i]=L.p[i];
        for(int i=0;i<b;i++)seq[n-1-i]=R.p[i];
        return true;
    }
    bool left=a<=b;
    Flank&A=left?L:R;Flank&D=left?R:L;
    int h=left?a:b,k=left?b:a;
    for(int z=0;z<s;z++){
        int x=order[z];if(!rem[x])continue;
        if(!left && b==0 && L.p[0]>x)continue;
        if(!extend(A,h,D,k,x))continue;
        rem[x]--;
        if(dfs(a+left,b+!left))return true;
        rem[x]++;
    }
    return false;
}
int main(){
    while(scanf("%d%d%d",&s,&K,&ms)==3){
        P=1;n=0;
        for(int i=0;i<s;i++){
            if(scanf("%d%d",w+i,red+i)!=2)return 2;
            rad[i]=P;P*=w[i]+1;n+=w[i];rem[i]=w[i];order[i]=i;
        }
        std::sort(order,order+s,[](int i,int j){return w[i]>w[j]||(w[i]==w[j]&&i<j);});
        bounds();nodes=leaves=0;std::fill_n(depth,33,0);
        for(int i=0;i<33;i++){L.cap[i][0]=R.cap[i][0]=K;}
        deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(ms);
        int status=0;
        try{if(dfs(0,0))status=2;}catch(int){status=1;}
        printf("%s %llu %llu",status==2?"SAT":status?"UNKNOWN":"EXHAUSTED",nodes,leaves);
        if(status==2){printf(" ");for(int j=0;j<n;j++)printf("%x",seq[j]);}
        else {int d=n;while(d && !depth[d])d--;printf(" %d",d);}
        puts("");fflush(stdout);
    }
}
"""
reps = [
    [(0,2),(0,3),(1,2),(1,4),(3,4)],
    [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
    [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
    [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]
cat = Path("/tmp/marked32-two-T-zoixmds9.json")
if cat.exists():
    raw=cat.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="3ece6ff219c18d8059c3dd85cea0f27e8981e12305f33f75fffcbd2fe23005e6"
    recs=json.loads(raw)
else:
    recs=[dict(edges=e,profiles=ps) for e,ps in zip(reps,[
        [(6,6,6,7,7)],[(5,1,5,1,4,1,7,1,7)],
        [(4,1,1,7,7,1,2,3,1,5)],[(1,5,1,1,5,7,6,6)]])]
def redmask(s,es):
    edges={tuple(sorted(p)) for p in es}
    return [sum(1<<j for j in range(s) if tuple(sorted((i,j))) not in edges) for i in range(s)]
def cert(p,red):
    n=len(p);L,R={},{};blue=set()
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:L[i,j]=R[i,j]=1;continue
            x,y=R[i,j-1],L[i+1,j]
            if red[p[i]]>>p[j]&1:L[i,j],R[i,j]=max(y,x+1),max(x,y+1)
            else:L[i,j],R[i,j]=y,x;blue.add((i,j))
    return max(L.values()),max(R.values()),blue

folder=Path(tempfile.mkdtemp(prefix="marked32-outer-"))
(folder/"outer.cpp").write_text(src)
exe=str(folder/"outer")
subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-std=c++17",
                str(folder/"outer.cpp"),"-o",exe],check=True)
print("replay directory",folder,flush=True)
proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def run(w,red,k,ms):
    args=[len(w),k,ms]+[t for z in zip(w,red) for t in z]
    proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
    st,n,l,det=proc.stdout.readline().split()
    if st=="SAT":
        p=tuple(int(i,16) for i in det)
        assert tuple(p.count(i) for i in range(len(w)))==tuple(w)
        a,b,blue=cert(p,red)
        assert max(a,b)<=k,(w,p,a,b,k)
        if len(p)==32:
            tris=sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                     for i,j,h in it.combinations(range(32),3))
            mask=sum(1<<z for z,e in enumerate(it.combinations(range(32),2)) if e in blue)
            print("CERTIFICATE",hex(mask),"red ranks",a,b,"blue triangles",tris,"/ 4960",flush=True)
            assert not tris
    return st,int(n),det

w=(2,2,1,1);perm=list(set(it.permutations((0,0,1,1,2,3))))
for bits in range(64):
    red=redmask(4,[e for j,e in enumerate(it.combinations(range(4),2)) if bits>>j&1])
    opt=min(max(cert(p,red)[:2]) for p in perm)
    for k in (3,4,5):
        st,_,_=run(w,red,k,2000)
        assert st==("SAT" if opt<=k else "EXHAUSTED"),(bits,k,opt,st)
print("exact feasibility agreed on 192 brute-force cases",flush=True)

jobs=[]
for cid,r in enumerate(recs):
    es=r["edges"]
    profiles=list(map(tuple,r["profiles"]))
    def ecount(w):return sum(w[i]*w[j] for i,j in es)
    by={}
    for w in profiles:by.setdefault(ecount(w),[]).append(w)
    # First test one profile at each density, then cycle through the rest.
    pool=[(j,-e,w) for e,rows in by.items() for j,w in enumerate(sorted(rows))]
    for j,(_,neg,w) in enumerate(sorted(pool)):
        jobs.append((j,cid,-neg,w,redmask(len(w),es)))
begin=time.monotonic();counts=Counter();log=[]
for j,cid,e,w,red in sorted(jobs):
    if time.monotonic()-begin>253:break
    st,n,det=run(w,red,13,1700 if j>1 else 4100)
    counts[cid,st]+=1;log.append((cid,w,e,st,n,det))
    if j<12 or len(log)%100==0 or st=="SAT":
        print("core",cid,"blue",e,"weights",w,st,"visited",n,
              "deepest accepted partial length / witness",det,flush=True)
    if st=="SAT":break
proc.stdin.close()
assert proc.wait()==0
(folder/"results.json").write_text(json.dumps(log))
print("RESULTS",sorted(counts.items()),"written",folder/"results.json",flush=True)
```
