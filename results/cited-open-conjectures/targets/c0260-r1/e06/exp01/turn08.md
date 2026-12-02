```python
from functools import lru_cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess

# Audit the order-23 coverage independently of the coloring solver.
# Suppressing a root not on a triangle gives an edge-marked simple cubic
# graph on 22 vertices. Unmark shortest cycles and count actual edge orbits.
# As an independent completeness check, sum 22!/|Aut(H)| and compare to
# the exact number of connected labelled cubic graphs from degree recursion.
@lru_cache(None)
def simple(n1, n2, n3):
    ns = [0, n1, n2, n3]
    if not any(ns):
        return 1
    d = max(i for i in range(1, 4) if ns[i])
    ns[d] -= 1
    ans = 0
    for a in range(min(ns[1], d) + 1):
        for b in range(min(ns[2], d-a) + 1):
            c = d-a-b
            if c <= ns[3]:
                ans += (comb(ns[1], a)*comb(ns[2], b)*comb(ns[3], c)
                        *simple(ns[1]-a+b, ns[2]-b+c, ns[3]-c))
    return ans

@lru_cache(None)
def connected(n):
    return simple(0, 0, n) - sum(comb(n-1, k-1)*connected(k)*simple(0, 0, n-k)
                                 for k in range(1, n))

print("Independent target, connected labelled cubic graphs at 22:", connected(22), flush=True)

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std;
using U=uint32_t;using Z=__int128;
constexpr int N=22;
U A[N];int lab[N],ordr[N],pathv[8],edgeid[N][N],eu[33],ev[33],par[33];
int q,first,block,active,limit,aut;
long long marked,graphs,orbits,visits;
Z mass,fact;
bool stop;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
U b(int i){return U(1)<<i;}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
void toggle(int x,int y){A[x]^=b(y);A[y]^=b(x);}
int findp(int i){while(i!=par[i])i=par[i]=par[par[i]];return i;}
void equal_code(){
    if(++aut==1){
        bool id=true;for(int i=0;i<N;i++)if(ordr[i]!=i)id=false;
        if(id)return;
    }
    for(int i=0;i<33;i++){
        int j=edgeid[ordr[eu[i]]][ordr[ev[i]]];
        if(i!=j)par[findp(i)]=findp(j);
    }
}
// In audit mode, an equality yields an automorphism; enumerate even twins.
template<bool audit> bool better(int r,int end,int next){
    int u=ordr[r];
    if(!audit && pc(A[u])!=3)return false;
    int f[3],nf=0;U row=0;
    for(U t=A[u];t;t&=t-1){
        int v=lo(t);if(lab[v]<0)f[nf++]=v;else row|=b(lab[v]);
    }
    for(int i=0;i<nf;i++)row|=b(next+i);
    U diff=row^A[r];
    if(diff)return !!(row&(diff&-diff));
    if(r+1==end){
        if(audit){if(next!=N)abort();equal_code();}
        return false;
    }
    if(nf>2)abort();
    for(int i=0;i<nf;i++){lab[f[i]]=next+i;ordr[next+i]=f[i];}
    bool ok=better<audit>(r+1,end,next+nf);
    if(!ok && nf==2){
        int v=f[0],w=f[1];
        if(audit || !(pc(A[v])==3 && pc(A[w])==3 && !((A[v]^A[w])&~(b(v)|b(w))))){
            swap(lab[v],lab[w]);swap(ordr[next],ordr[next+1]);
            ok=better<audit>(r+1,end,next+nf);
        }
    }
    for(int i=0;i<nf;i++)lab[f[i]]=-1;
    return ok;
}
bool canonical(int end){
    fill(lab,lab+N,-1);
    for(int rot=0;rot<q;rot++)for(int dir:{1,-1}){
        for(int i=0;i<q;i++){
            int u=(rot+q+i*dir)%q;lab[u]=i;ordr[i]=u;
        }
        if(better<false>(0,end,q))return false;
    }
    return true;
}
bool walk(int k,U mask){
    int x=pathv[k-1];
    if(k==q){
        if(!(A[x]&b(pathv[0])))return false;
        fill(lab,lab+N,-1);
        for(int i=0;i<q;i++){lab[pathv[i]]=i;ordr[i]=pathv[i];}
        return better<true>(0,N,q);
    }
    U t=A[x]&~mask;
    if(k+1==q)t&=A[pathv[0]];
    for(;t;t&=t-1){
        int v=lo(t);pathv[k]=v;
        if(walk(k+1,mask|b(v)))return true;
    }
    return false;
}
void audit(){
    marked++;aut=0;int m=0;
    for(int x=0;x<N;x++)for(U s=A[x]&~(b(x+1)-1);s;s&=s-1){
        int y=lo(s);eu[m]=x;ev[m]=y;par[m]=m;
        edgeid[x][y]=edgeid[y][x]=m++;
    }
    if(m!=33)abort();
    for(int x=0;x<N;x++){
        pathv[0]=x;
        if(walk(1,b(x)))return;
    }
    if(!aut || fact%aut)abort();
    graphs++;mass+=fact/aut;
    for(int i=0;i<m;i++)orbits+=(findp(i)==i);
}
bool reject(int x,int y){
    if(q==3)return false;
    if(A[x]&A[y])return true;
    U reach=A[x]|b(x);
    for(int d=2;d<=q-3;d++){
        U z=reach;
        for(U t=reach;t;t&=t-1)z|=A[lo(t)];
        reach=z;if(reach&A[y])return true;
    }
    return false;
}
void search(int len);
void add(int len,int x,int nf,U old){
    int ins[3],k=0;
    for(U t=old;t;t&=t-1){
        int y=lo(t);
        if(reject(x,y)){while(k)toggle(x,ins[--k]);return;}
        toggle(x,y);ins[k++]=y;
    }
    for(int i=0;i<nf;i++){toggle(x,len+i);ins[k++]=len+i;}
    search(len+nf);while(k)toggle(x,ins[--k]);
}
void search(int len){
    if(stop)return;
    if((++visits&32767)==0 && sec()>limit){stop=true;return;}
    int x=0;while(x<len && pc(A[x])==3)x++;
    if(x==len && len<N)return;
    if(x>=2 && !canonical(x))return;
    bool entry=!active && (x>=9 || x==len);
    if(entry){block++;if(block<first)return;active=block;}
    if(x==len)audit();
    else{
        int d=3-pc(A[x]);if(d<1 || d>2)abort();
        U avail=0;
        for(int i=x+1;i<len;i++)if(pc(A[i])<3 && !(A[x]&b(i)))avail|=b(i);
        if(len+d<=N)add(len,x,d,0);
        for(U t=avail;t;t&=t-1){
            int i=lo(t);if(len+d-1<=N)add(len,x,d-1,b(i));
            if(d==2)for(U s=t&(t-1);s;s&=s-1)add(len,x,0,b(i)|b(lo(s)));
        }
    }
    if(entry)active=0;
}
string decimal(Z z){string s;do{s+=char('0'+z%10);z/=10;}while(z);reverse(s.begin(),s.end());return s;}
int main(int argc,char**argv){
    q=atoi(argv[1]);first=atoi(argv[2]);limit=atoi(argv[3]);
    fact=1;for(int i=1;i<=N;i++)fact*=i;
    for(int i=0;i<q;i++)toggle(i,(i+1)%q);
    search(q);
    printf("%d %s %d %lld %lld %lld %s %.2f\n",q,stop?"PARTIAL":"EXHAUSTIVE",block,
           marked,graphs,orbits,decimal(mass).c_str(),sec());
}
'''
with TemporaryDirectory() as td:
    cpp, exe = Path(td)/"audit.cc", Path(td)/"audit"
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(cpp), "-o", str(exe)], check=True)
    t0 = monotonic()
    rows = []
    print("girth status block cycle-marked unmarked edge-orbits labelled seconds", flush=True)
    for q in (7, 6, 5, 4, 3):
        budget = int(277-(monotonic()-t0))
        if budget < 2:
            break
        r = subprocess.check_output([str(exe), str(q), "1", str(budget)],
                                    text=True, timeout=budget+8)
        print(r, end="", flush=True)
        g, status, block, marked, unmarked, orbits, mass, dt = r.split()
        if status != "EXHAUSTIVE":
            break
        assert int(marked) == {3:11747505, 4:3712257, 5:405169, 6:3248, 7:0}[q]
        rows.append((int(unmarked), int(orbits), int(mass)))
    if len(rows) == 5:
        unmarked, orbits, mass = map(sum, zip(*rows))
        assert mass == connected(22)
        # Root-triangle with distinct outside neighbors contracts to a
        # (p-2)-lobe; with coincident outside neighbor remove its pendant
        # diamond to get a (p-4)-lobe. Both operations are bijections.
        triangle = 15337962 + 1059165
        print("Coverage audit passed. Unmarked cubic bases:", unmarked,
              "p=23 nontriangle-root lobes:", orbits, "triangle-root lobes:", triangle,
              "all nonisomorphic p=23 lobes:", orbits+triangle)
```
