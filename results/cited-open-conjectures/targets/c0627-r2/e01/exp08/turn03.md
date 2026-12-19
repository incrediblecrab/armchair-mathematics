```python
# Monotone box cover: test arbitrary K6 capacities, not just full-edge cores.
# A factor at the lower corner certifies every capacity vector in that box.
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using C=array<int,15>;
int U[15],V[15],edgeid[6][6],S[729],T[729],R[729],pw[16],L;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct Profile {array<int,6> h; int odd; array<signed char,729> need;};
vector<Profile> H;
void init(){
 int j=0; for(int u=0;u<6;u++)for(int v=u+1;v<6;v++){
 U[j]=u; V[j]=v; edgeid[u][v]=edgeid[v][u]=j++;}
 pw[0]=1;for(int e=0;e<15;e++)pw[e+1]=3*pw[e];
 j=0;for(int s=0;s<64;s++){int a=63^s;for(int t=a;;t=(t-1)&a){
 S[j]=s;T[j]=t;R[j++]=a^t;if(!t)break;}}
 for(int i=0;i<15625;i++){int a=i,sum=0;Profile f{};int sub[64]={};
 for(int v=0;v<6;v++){f.h[v]=a%5;a/=5;sum+=f.h[v];f.odd|=(f.h[v]&1)<<v;}
 if(sum!=10)continue;
 for(int m=1;m<64;m++)sub[m]=sub[m&(m-1)]+f.h[ix(m)];
 for(int k=0;k<729;k++)f.need[k]=9*(sub[T[k]]-sub[S[k]]);
 H.push_back(f);}
 stable_sort(H.begin(),H.end(),[](auto &a,auto &b){
 int x=0,y=0;for(int i=0;i<6;i++){x+=a.h[i]*a.h[i];y+=b.h[i]*b.h[i];}return x<y;});
}
long long calls=0,nodes=0,cert=0;int last=0;
bool factor(const C &c){
 calls++;int d[6]={},adj[6]={},od[6]={},a[6][6]={};
 for(int e=0;e<15;e++){int u=U[e],v=V[e],x=c[e];
 d[u]+=x;d[v]+=x;a[u][v]=a[v][u]=x;
 if(x){adj[u]|=1<<v;adj[v]|=1<<u;}
 if(x&1){od[u]|=1<<v;od[v]|=1<<u;}}
 int maxh=0;for(int v=0;v<6;v++)maxh+=d[v]/9;if(maxh<10)return false;
 int b[729],comp[64][6],oddcut[64][6],nc[64]={},k=0;
 for(int s=0;s<64;s++){int ds[6]={},bs[64]={},a0=63^s;
 for(int u=0;u<6;u++)for(int m=a0;m;m&=m-1)ds[u]+=a[u][ix(m)];
 for(int m=1;m<64;m++)bs[m]=bs[m&(m-1)]+ds[ix(m)];
 for(int t=a0;;t=(t-1)&a0){b[k++]=bs[t];if(!t)break;}
 for(int rem=s;rem;){int cc=0,front=rem&-rem,bound=0;
 while(front){int v=ix(front);cc|=1<<v;bound^=od[v];
 front=(front| (adj[v]&rem)) & ~cc;}
 comp[s][nc[s]]=cc;oddcut[s][nc[s]++]=bound;rem^=cc;}}
 int hot[729],nh=0;
 auto violates=[&](const Profile &f,int i){
 int slack=b[i]-f.need[i],r=R[i]; if(slack<0)return true;
 if(slack>=nc[r]||nc[r]<=1)return false;
 int tau=0;for(int j=0;j<nc[r];j++)
 tau+=(pc(comp[r][j]&f.odd)+pc(oddcut[r][j]&T[i]))&1;
 return slack<tau;};
 for(int z=-1;z<(int)H.size();z++){if(z==last)continue;int id=z<0?last:z;
 auto &f=H[id];bool ok=true;
 for(int v=0;v<6;v++)if(9*f.h[v]>d[v]){ok=false;break;}if(!ok)continue;
 for(int j=0;j<nh;j++)if(violates(f,hot[j])){ok=false;break;}if(!ok)continue;
 for(int i=0;i<729;i++)if(violates(f,i)){ok=false;hot[nh++]=i;break;}
 if(ok){last=id;return true;}}
 return false;
}
using Clock=chrono::steady_clock;
Clock::time_point endtime; C fail;
int cover(C lo,C hi,int sl,int su){
 nodes++;
 if((nodes&255)==0 && Clock::now()>endtime)return -1;
 if(su<L)return 1;
 int budget=su-L,e0=-1,best=-1;
 for(int i=0;i<15;i++){
 int nlo=max(lo[i],hi[i]-budget);sl+=nlo-lo[i];lo[i]=nlo;
 int score=(hi[i]-lo[i])*16+lo[i];
 if(hi[i]>lo[i] && score>best){best=score;e0=i;}}
 if(factor(lo)){cert++;return 1;}
 if(sl>=L){fail=lo;return 0;}
 if(e0<0)abort();
 int e=e0,l=lo[e],h=hi[e],mid=(l+h)/2;
 hi[e]=mid;int v=cover(lo,hi,sl,su-h+mid);if(v!=1)return v;
 hi[e]=h;lo[e]=mid+1;return cover(lo,hi,sl+mid+1-l,su);
}
int main(int argc,char**argv){
 init();L=atoi(argv[1]);endtime=Clock::now()+chrono::seconds(atoi(argv[2]));
 using Tab=array<array<int,243>,3>;
 vector<Tab> tabs;array<int,6> p={0,1,2,3,4,5};
 do{Tab t{};for(int g=0;g<3;g++)for(int x=1;x<243;x++){int y=x,val=0;
 for(int j=0;j<5;j++){int e=g*5+j;val+=(y%3)*pw[edgeid[p[U[e]]][p[V[e]]]];y/=3;}
 t[g][x]=val;}tabs.push_back(t);}while(next_permutation(p.begin(),p.end()));
 vector<unsigned char> seen(pw[15]);int orbits=0;
 long long covered=0,ways[31]={1};
 for(int j=0;j<15;j++)for(int x=2*j+2;x>=1;x--)
 ways[x]+=(x>=1?ways[x-1]:0)+(x>=2?ways[x-2]:0);
 for(int code=pw[15]-1;code>=0;code--){if(seen[code])continue;
 C lo,hi;int y=code,sl=0;for(int e=0;e<15;e++){
 sl+=(lo[e]=3*(y%3));hi[e]=lo[e]+2;y/=3;}
 if(sl+30<L || sl>L)continue;
 int a=code%243,b=code/243%243,c=code/59049,w=0;
 for(auto &t:tabs){int z=t[0][a]+t[1][b]+t[2][c];
 if(!seen[z]){seen[z]=1;w++;}}
 int res=cover(lo,hi,sl,sl+30);
 if(res!=1){printf("L=%d %s complete_orbits=%d exact_length_vectors_covered=%lld nodes=%lld oracle=%lld\n",
 L,res==0?"FACTOR_FREE":"BUDGET",orbits,covered,nodes,calls);
 if(!res){printf("factor-free cap:");for(int x:fail)printf(" %d",x);puts("");}
 return 0;}
 orbits++;covered+=w*ways[L-sl];
 }
 printf("L=%d ALL exact_length_vectors=%lld ternary_orbits=%d nodes=%lld positive_boxes=%lld\n",
 L,covered,orbits,nodes,cert);
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler: box-cover search not run.")
else:
    from math import comb
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"cover.cpp").write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(p/"cover.cpp"), "-o", str(p/"cover")], check=True)
        for L, seconds in [(85,115),(79,80),(76,65)]:
            # At q=9d, floor(cap/d) is a q=9 capacity vector. Its
            # sum is >= ceil(75+10/d), giving 85, 79, or >=76.
            total = sum((-1)**j*comb(15,j)*comb(L-9*j+14,14) for j in range(L//9+1))
            s = subprocess.check_output([str(p/"cover"), str(L), str(seconds)], text=True)
            print("expected exact-length population", total, s.strip(), flush=True)
            if " ALL " in s:
                assert "exact_length_vectors="+str(total)+" " in s
            if "BUDGET" in s:
                break
```
