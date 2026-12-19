```python
from itertools import product
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time

A = [(s*x,s*y,s,s) for s in (1,-1) for x,y in product((0,1,2,5),repeat=2)]
def pair(d,q,x,e):
    z=x*(1-4*e)
    return d+z,min(q+z,d+z-4*max(0,-x if e else x))
def pack(v):
    assert all(-256<=x<256 for x in v)
    return sum((x+256)<<(10*i) for i,x in enumerate(v))
def flags(n): return sum(512<<(10*i) for i in range(n))
def mini(S):
    out=[]; ps=[]
    for v in sorted(set(S)):
        p=pack(v); f=flags(len(v))
        if not any(((p+f-u)&f)==f for u in ps):
            out.append(v); ps.append(p)
    return tuple(out)
@lru_cache(None)
def step(T,j):
    x,y,s,_=A[j]; out=[]
    for d,q,f,z,p,b in T:
        for i in range(3):
            nd,nq=pair(d,q,x,i==0); nf,nz=pair(f,z,y,i==1)
            lo,hi=p+s,b+s
            if i==2:
                if s>0: hi-=4*s
                else: lo-=4*s
                lo,hi=sorted((lo,hi))
            if max(nq,nz,hi-4)<=0: out.append((nd,nq,nf,nz,lo,hi))
    return mini(out)
f6=flags(6)
def covers(U,T):
    return all(any(((v+f6-u)&f6)==f6 for u in U) for v in T)
W=[()]; S=[((0,)*6,)]; P=[(pack((0,)*6),)]
for w,T in zip(W,S):
    for j in sorted(range(32),key=A.__getitem__):
        H=step(T,j); h=tuple(map(pack,H))
        if not any(covers(h,t) for t in P):
            W.append(w+(j,)); S.append(H); P.append(h)
keep=[i for i,h in enumerate(P) if not any(k!=i and covers(h,t)
      and (k<i or not covers(t,h)) for k,t in enumerate(P))]
@lru_cache(None)
def labeled(w):
    if not w: return ((0,)*8,)
    return mini(v for u in labeled(w[:-1]) for a in range(4)
                for v in [tuple(z for i,x in enumerate(A[w[-1]])
                          for z in pair(*u[2*i:2*i+2],x,i==a))]
                if max(v[1::2])<=0)
def rank(w):
    k=max(sum(3*d+q<=0 for d,q in zip(u[::2],u[1::2])) for u in labeled(w))
    return k,-len(w),w
words=sorted((W[i] for i in keep),key=rank)
assert len(words)==168 and sum(len(labeled(w)) for w in words)==1879
data=[str(len(words))]
for w in words:
    data.append(str(len(labeled(w))))
    data.extend(" ".join(map(str,u)) for u in labeled(w))
print("reference IDs in this run are priority ranks; first 18 words:",
      words[:18],flush=True)

# For fixed c-recipient and row, b is its POSITIVE deficit slope if
# repair-eligible, otherwise zero. Ordinary items alone have deficit d
# and best repair r. Over 0<=q<=M the componentwise maximum (D,Q) is
# (d+b*M, d-(4-b)*r). Both coordinates are exact maxima, not necessarily
# at the same q. For q>M the corrected deficit is nonincreasing at every
# prefix, so fairness on the box implies fairness everywhere.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#ifdef __SSE2__
#include <emmintrin.h>
#endif
using namespace std;
using V=array<int16_t,8>;
using F=vector<V>;
using H=array<F,4>;
int X[32][4], M[4]={5,5,1,1}, B[2][4][4];
vector<F> refs;
vector<V> low;
vector<int> orderR;
bool le(const V&a,const V&b){
#ifdef __SSE2__
    return !_mm_movemask_epi8(_mm_cmpgt_epi16(
       _mm_loadu_si128((const __m128i*)a.data()),
       _mm_loadu_si128((const __m128i*)b.data())));
#else
    for(int k=0;k<8;k++) if(a[k]>b[k])return false;
    return true;
#endif
}
void pareto(F& f){
    sort(f.begin(),f.end());
    f.erase(unique(f.begin(),f.end()),f.end());
    int n=0;
    for(int k=0;k<(int)f.size();k++){
        bool dominated=false;
        for(int j=0;j<n;j++)if(le(f[j],f[k])){dominated=true;break;}
        if(!dominated) f[n++]=f[k];
    }
    f.resize(n);
}
H enter(int id,int sg){
    H h;
    for(int a=0;a<4;a++){
        for(auto u:refs[id]){
            bool ok=true;
            for(int i=0;i<4;i++){
                int b=B[sg][a][i],d=u[2*i],r=(d-u[2*i+1])/4;
                u[2*i]=d+b*M[i]; u[2*i+1]=d-(4-b)*r;
                if(u[2*i+1]>0)ok=false;
            }
            if(ok)h[a].push_back(u);
        }
        pareto(h[a]);
    }
    return h;
}
H advance(const H&h,int sg,int j){
    H out;
    for(int a=0;a<4;a++){
        for(const auto&u:h[a])for(int owner=0;owner<4;owner++){
            V v; bool ok=true;
            for(int i=0;i<4;i++){
                int b=B[sg][a][i],x=X[j][i],z=x*(1-4*(owner==i));
                int r=max(0,owner==i?-x:x);
                v[2*i]=u[2*i]+z;
                v[2*i+1]=min(int(u[2*i+1])+z,v[2*i]-b*M[i]-(4-b)*r);
                if(v[2*i+1]>0){ok=false;break;}
            }
            if(ok)out[a].push_back(v);
        }
        pareto(out[a]);
    }
    return out;
}
int reenter(const H&h){
    V mn;mn.fill(30000);
    for(const auto&f:h)for(const auto&u:f)for(int k=0;k<8;k++)mn[k]=min(mn[k],u[k]);
    for(int j:orderR){
        if(!le(mn,low[j]))continue;
        bool all=true;
        for(const auto&v:refs[j]){
            bool some=false;
            for(const auto&f:h){
                for(const auto&u:f)if(le(u,v)){some=true;break;}
                if(some)break;
            }
            if(!some){all=false;break;}
        }
        if(all)return j;
    }
    return -1;
}
int sizeH(const H&h){int k=0;for(auto&f:h)k+=f.size();return k;}
using Clock=chrono::steady_clock;
auto beginT=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-beginT).count();}
vector<int> hist;
int exhausted=0,minNon=1000000,maxNon=0;
void missing(int id,int sg){
    if(exhausted++<6){cout<<"NO UNIFORM MAP id "<<id<<" c-sign "<<(sg?1:-1)<<" V";
       for(int x:hist)cout<<" "<<x;cout<<" (not a counterexample)\n"<<flush;}
}
struct Stat{uint64_t nodes=0,pruned=0,uniformOnly=0,empty=0;};
Stat st[20];
bool dfs(int id,int sg,const H&h,const vector<int>&alpha,int depth,int limit,double deadline){
    if(sec()>deadline)return false;
    auto&z=st[depth];z.nodes++;
    int n=sizeH(h);
    if(!n){z.empty++;missing(id,sg);return true;}
    if(reenter(h)>=0){z.pruned++;return true;}
    if(depth==limit){z.uniformOnly++;minNon=min(minNon,n);maxNon=max(maxNon,n);return true;}
    for(int j:alpha){
        hist.push_back(j);
        bool done=dfs(id,sg,advance(h,sg,j),alpha,depth+1,limit,deadline);
        hist.pop_back();
        if(!done)return false;
    }
    return true;
}
void batch(const char*name,vector<int> alph,int depth,int nr,double deadline){
    fill(begin(st),end(st),Stat{}); int completed=0; bool stop=false;
    for(int id=0;id<nr&&!stop;id++)for(int sg=0;sg<2;sg++){
        if(!dfs(id,sg,enter(id,sg),alph,0,depth,deadline)){stop=true;break;}
        completed++;
    }
    cout<<name<<" complete (W,sign) pairs "<<completed<<" alphabet "<<alph.size()<<" depth "<<depth
        <<"; by depth: (visited, all-tail reentry, uniform at horizon only, empty)\n";
    for(int k=0;k<=depth;k++)cout<<k<<" "<<st[k].nodes<<" "<<st[k].pruned<<" "<<st[k].uniformOnly<<" "<<st[k].empty<<"\n";
    cout<<flush;
}
int main(){
    int n;cin>>n; refs.resize(n);low.resize(n);
    for(int j=0;j<n;j++){
        int m;cin>>m;refs[j].resize(m);low[j].fill(30000);
        for(auto&u:refs[j])for(int k=0;k<8;k++){int x;cin>>x;u[k]=x;low[j][k]=min(low[j][k],u[k]);}
        orderR.push_back(j);
    }
    stable_sort(orderR.begin(),orderR.end(),[](int j,int k){return refs[j].size()<refs[k].size();});
    int val[4]={0,1,2,5};
    for(int j=0;j<32;j++){int s=j<16?1:-1;X[j][0]=s*val[(j/4)%4];X[j][1]=s*val[j%4];X[j][2]=X[j][3]=s;}
    for(int sg=0;sg<2;sg++)for(int a=0;a<4;a++)for(int i=0;i<4;i++)B[sg][a][i]=max(0,(sg?1:-1)*(1-4*(a==i)));
    vector<int> all,chores;
    for(int j=16;j<32;j++)chores.push_back(j);
    all=chores;for(int j=0;j<16;j++)all.push_back(j);
    batch("four middle chore types",{21,22,25,26},4,n,45);
    batch("all chore types",chores,4,18,98);
    batch("full pool alphabet",all,4,18,155);
    mt19937 rng(261123782);uint64_t drawn=0,reset=0,survived=0,empty=0,limited=0;
    int by[15]={},hardId=-1,hardS=0,best=0;vector<int> hardV;
    while(sec()<212 && drawn<30000){
        int id=drawn%168,sg=(drawn/168)%2;
        H h=enter(id,sg);hist.clear();drawn++;
        for(int k=0;;k++){
            int nst=sizeH(h);
            if(!nst){empty++;missing(id,sg);break;}
            if(reenter(h)>=0){reset++;by[k]++;break;}
            if(k>best){best=k;hardId=id;hardS=sg;hardV=hist;}
            if(k==14){survived++;break;}
            if(nst>2500){limited++;break;}
            int j=(rng()%100<84?16:0)+rng()%16;
            hist.push_back(j);h=advance(h,sg,j);
        }
    }
    cout<<"sample paths "<<drawn<<" reentered "<<reset<<" uniform through 14 without reentry "<<survived
        <<" empty "<<empty<<" frontier cap "<<limited<<"\nreentries by depth:";
    for(int x:by)cout<<" "<<x;
    cout<<"\nlongest non-reentry "<<best<<" id "<<hardId<<" c-sign "<<(hardS?1:-1)<<" V";
    for(int x:hardV)cout<<" "<<x;
    cout<<"\nterminal non-reentered frontier size range "<<minNon<<" "<<maxNon<<"\n";
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp); (p/"search.cpp").write_text(src)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc,"C++ compiler unavailable"
    subprocess.run([cc,"-O3","-std=c++17",str(p/"search.cpp"),"-o",str(p/"search")],check=True)
    subprocess.run([str(p/"search")],input="\n".join(data),text=True,check=True)
```
