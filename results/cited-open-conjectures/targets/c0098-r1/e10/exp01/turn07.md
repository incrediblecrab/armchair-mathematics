```python
from collections import Counter
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import base64, json, shutil, subprocess, zlib

packed = {
    5:"c-o7OjyBZ+K|{k>o#<!-9YY->9djLHqu5vwA0kIk)(E$(83Dam&5i{Cih?76",
    4:"c-oDUK?=Yy2n0Xmp-HpmG2;KfQA+43$)tEu26tC5BASgVB`xBzGWvX{j~!`6dLwOnD)bfl3Vj`w9hE!m3Ns5c3sMP`HBq-d!McUM+7!$F{fyIZEN;pN_28N7",
    3:"c-oDTQ3}8?2tzOA$86JGM!f$uw!ubW&}Yey@Q6_o5#6TT(;^OYYnjjZfpKdI3-5~?;|^H7T)e!ve6af@xA-)1wm4gyjg_d%-s-Gu?f-pV_S=Y0",
}
live = [(tuple(D),tuple(A)) for v in packed.values()
        for D,aa in json.loads(zlib.decompress(base64.b85decode(v))) for A in aa]
assert len(live)==46 and all(len(set(d for d in D if d>10))==1 for D,A in live)

src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using M=uint64_t;
struct Site { int id; M cost; };
constexpr int N=37*36;
unsigned char b[N][N];
unsigned short canon[N][N];
int iv[37],y[N],k,lim,A[6],sel[38],height[37];
M ax[N],base,bit[38];
vector<Site> pool[38];
map<M,int> out;
unsigned long long nodes;

void visit(int n,M B,M U,int first){
    auto &v=pool[n];
    for(size_t i=0;i<v.size();++i){
        auto [id,S]=v[i];
        int h=y[id],f=height[h],lo=n==1?id:first;
        if(f>=k || (h!=1 && f>=height[1]))continue;
        if(n==1 && canon[0][id]<id)continue;
        M C=B|S;
        int d=__builtin_popcountll(C);
        if(k+n+1+d>36)continue;
        int count[37]={};
        bool valid=true;
        for(int j=0;j<n;++j){
            int s=b[id][sel[j]];
            if(s<37 && 1+(++count[s])+int((ax[id]>>s)&1)>k){
                valid=false;break;
            }
        }
        if(!valid)continue;
        ++nodes;
        M V=U+(M(1)<<(6*f));
        auto t=out.emplace(V,d);
        if(!t.second)t.first->second=min(t.first->second,d);
        if(k+n+2+d>36)continue;
        sel[n]=id; ++height[h];
        auto &w=pool[n+1]; w.clear();
        for(size_t j=i+1;j<v.size();++j){
            int q=v[j].id,hq=y[q];
            if(height[hq]>=k || (hq!=1 && height[hq]>=height[1] && h!=1))continue;
            // Choose the least possible second site among all normalized
            // representatives whose anchor is in a largest fiber. If that
            // second site has y>1, all occupied fibers must be singletons.
            if((lo>=37 || (h==1 && hq==1)) && canon[id][q]<lo)continue;
            if((lo>=37 || hq==1) && canon[0][q]<lo)continue;
            M S1=v[j].cost|bit[b[id][q]];
            if(__builtin_popcountll(C|S1)<=lim)w.push_back({q,S1});
        }
        if(!w.empty())visit(n+1,C,V,lo);
        --height[h];
    }
}
int main(){
    if(scanf("%d%d",&k,&lim)!=2)return 1;
    for(int i=1;i<37;++i)for(int j=1;j<37;++j)if(i*j%37==1)iv[i]=j;
    for(int i=0;i<37;++i)bit[i]=M(1)<<i;
    for(int j=0;j<k;++j){
        if(scanf("%d",A+j)!=1)return 2;
        base|=bit[A[j]];
    }
    for(int i=0;i<N;++i)y[i]=i/37+1;
    int least[N];
    for(int id=0;id<N;++id)least[id]=id;
    for(int a=1;a<37;++a)for(int t=0;t<37;++t){
        bool ok=true;
        for(int i=0;i<k;++i)if(!(base&bit[(a*A[i]+t)%37]))ok=false;
        if(!ok)continue;
        for(int j=0;j<N;++j){
            int xx=(a*(j%37)+t*(38-y[j]))%37;
            least[j]=min(least[j],(y[j]-1)*37+xx);
        }
    }
    for(int i=0;i<N;++i)for(int j=0;j<i;++j){
        b[i][j]=b[j][i]=(y[i]==y[j]?37:(37+j%37-i%37)*iv[(37+y[i]-y[j])%37]%37);
        int a=y[j]*iv[y[i]]%37,c=iv[a];
        int x=(37*37+j%37-(i%37)*a)%37;
        int z=(37*37+i%37-(j%37)*c)%37;
        canon[i][j]=canon[j][i]=min(least[(a-1)*37+x],least[(c-1)*37+z]);
    }
    for(auto &v:pool)v.reserve(N);
    sel[0]=0;height[1]=1;out[1]=k;
    for(int id=1;id<N;++id){
        for(int j=0;j<k;++j)ax[id]|=bit[(37+A[j]-id%37)*iv[y[id]]%37];
        M S=ax[id]|bit[b[0][id]];
        if(__builtin_popcountll(base|S)<=lim)pool[1].push_back({id,S});
    }
    visit(1,base,1,0);
    printf("%llu\n",nodes);
    for(auto [U,d]:out)printf("%llu:%d ",(unsigned long long)U,d);
    puts("");
}
"""

@cache
def decode(n):
    return () if not n else (n&63,)+decode(n>>6)

def options(D,A,row):
    r,k,E=len(D),len(A),36-sum(D)
    return tuple(tuple(sorted((u for u,cost in row if cost<=d
                               and sum(u)<=min(36-k-d,E+(r-2)*min(k,d-k+1))
                               and sum(max(0,a-r+2) for a in u)<=E),
                              key=lambda u:(-sum(u),u))) for d in D)

divs=[q for q in range(1,37) if 36%q==0]
@cache
def ratios(a,b):
    return min(q*((a+q-1)//q+(b+q-1)//q-1) for q in divs)

def joint(D,k,O):
    r,E=len(D),36-sum(D)
    other={(i,j):[sum(d>=h for m,d in enumerate(D) if m!=i and m!=j)
                  for h in range(1,2*k)] for i in range(r) for j in range(i)}
    def dfs(i,left,chosen,indices,layers):
        if i==r:return chosen if left==0 else None
        start=indices[-1] if i and D[i]==D[i-1] else 0
        for a in range(start,len(O[i])):
            u=O[i][a]; n=sum(u)
            if not r-i-1<=left-n<=sum(sum(v[0]) for v in O[i+1:]):continue
            if any(n+sum(v)-k>36-D[i]-D[j] for j,v in enumerate(chosen)):continue
            L=list(layers)
            for j,v in enumerate(chosen):
                c=other[i,j]
                for s,x in enumerate(u):
                    for t,y in enumerate(v):
                        L[s+t]=max(L[s+t],ratios(x,y)-c[s+t])
            for h in range(len(L)-2,-1,-1):L[h]=max(L[h],L[h+1])
            if sum(L)<=E:
                w=dfs(i+1,left-n,chosen+(u,),indices+(a,),L)
                if w is not None:return w
        return None
    return dfs(0,37-k,(),(),[0]*(2*k-1))

with TemporaryDirectory() as td:
    exe=str(Path(td)/"local")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-mpopcnt","-","-o",exe],
                   text=True,input=src,check=True)
    t0=monotonic()
    stats=Counter()
    for cut in (11,12,13,14):
        for A in sorted({A for D,A in live if max(D)==cut},key=lambda a:(-len(a),a)):
            pairs=[D for D,aa in live if aa==A and max(D)==cut]
            k=len(A)
            remaining=min(85,250-(monotonic()-t0))
            if remaining<2:
                print("deferred",A,cut,pairs,flush=True)
                continue
            try:
                ans=subprocess.check_output([exe],text=True,timeout=remaining,
                        input=f"{k} {cut} "+" ".join(map(str,A))+"\n").splitlines()
            except subprocess.TimeoutExpired:
                print("deferred after timeout",A,cut,pairs,flush=True)
                continue
            row=[(decode(int(u)),int(c)) for u,c in (t.split(":") for t in ans[1].split())]
            cap=[max(sum(u) for u,c in row if c<=d) for d in range(k,cut+1)]
            print("A",A,"d",cut,"nodes",ans[0],"capacity series",cap,flush=True)
            for D in pairs:
                O=options(D,A,row)
                total=sum(max(map(sum,us),default=0) for us in O)
                if not all(O) or total<37-k:
                    state="total";w=None
                else:
                    w=joint(D,k,O)
                    state="joint" if w is None else "survives"
                stats[k,cut,state]+=1
                print(" ",D,"first failure",state,"supply",total,"need",37-k,
                      "" if w is None else w,flush=True)
    print("counts",sorted(stats.items()),"tested",sum(stats.values()),"of",len(live))
```
