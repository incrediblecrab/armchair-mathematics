```python
from math import comb
from itertools import product
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from sympy import primerange
import subprocess

# Intersect BOTH projected endpoint lattices on the SAME assignments.
# On each prime block, the sum S of the two deviation bits is ternary.
# Their difference D is signed ternary, with supp(D) exactly {i:S_i=1}.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
struct P {int x,y;};
P add(P a,P b,int p){int x=a.x+b.x,y=a.y+b.y;return {x>=p?x-p:x,y>=p?y-p:y};}
P sub(P a,P b,int p){return add(a,{b.x?p-b.x:0,b.y?p-b.y:0},p);}
U hashk(U x){x^=x>>16;x*=0x7feb352dU;return x^(x>>15);}
struct Tab {vector<int> head,link;vector<U> keys;vector<P> right;};
struct Stage {
 int p,a,b,h;P target[2],shift{};vector<P> col[2];Tab tab[2];bool ready=false;
};
vector<Stage> stages;
vector<pair<U,U>> assignment;
U one[729],two[729],want,live,p3[18];
bool cut=false;
L slots=0,probes=0,paired=0,peakD=0;
chrono::steady_clock::time_point deadline;

vector<P> sums(Stage& s,int d,int a,int b){
 vector<P> v(p3[b-a]);
 for(int j=a;j<b;++j){int f=p3[j-a];for(int i=0;i<2*f;++i)v[i+f]=add(v[i],s.col[d][j],s.p);}
 return v;
}
void prepare(Stage& s){
 if(s.ready)return;
 U N=p3[s.h-s.a], R=p3[s.b-s.h];
 if((slots+=2*(N+R))>16000000){cut=true;return;}
 s.ready=true;
 for(int d:{0,1}){
  auto& t=s.tab[d];auto v=sums(s,d,s.a,s.h);
  int size=1;while(size<(int)N)size*=2;
  t.head.assign(size,-1);t.link.resize(N);t.keys.resize(N);
  for(int i=0;i<(int)N;++i){
   U k=v[i].x*s.p+v[i].y,b=hashk(k)&(size-1);
   t.keys[i]=k;t.link[i]=t.head[b];t.head[b]=i;
  }
  t.right=sums(s,d,s.h,s.b);
 }
}
void masks(U t,U& A,U& B){
 A=one[t%729];B=two[t%729];t/=729;
 A|=one[t%729]<<6;B|=two[t%729]<<6;t/=729;
 A|=one[t]<<12;B|=two[t]<<12;
}
void visit(int g,int root){
 if(cut||live==want||(root>=0&&((live>>root)&1)))return;
 if(g==(int)stages.size()){live|=U(1)<<root;return;}
 auto& s=stages[g];prepare(s);if(cut)return;
 P target[2]={s.target[0],add(s.target[1],s.shift,s.p)};
 for(int t=0;t<g;++t){
  U l=assignment[t].first,r=assignment[t].second;
  for(int j=stages[t].a;j<stages[t].b;++j,l>>=1,r>>=1){
   if(l&1){target[0]=sub(target[0],s.col[0][j],s.p);target[1]=sub(target[1],s.col[1][j],s.p);}
   if(r&1){target[0]=sub(target[0],s.col[0][j],s.p);target[1]=add(target[1],s.col[1][j],s.p);}
  }
 }
 U full=(U(1)<<(s.b-s.a))-1, h=s.h-s.a;
 unordered_multimap<U,U> ds;
 for(int d:{1,0}){
  auto& t=s.tab[d];
  for(U j=0;j<t.right.size();++j){
   if((!(++probes&65535))&&chrono::steady_clock::now()>=deadline){cut=true;return;}
   P z=sub(target[d],t.right[j],s.p);U k=z.x*s.p+z.y;
   for(int i=t.head[hashk(k)&(t.head.size()-1)];i>=0;i=t.link[i]){
    if(t.keys[i]!=k)continue;
    U a,b,c,e;masks(i,a,b);masks(j,c,e);
    a|=c<<h;b|=e<<h;
    if(d){
     ds.emplace(full^a,b);
     if(ds.size()>600000){cut=true;return;}
    }else{
     int rr=root;
     if(!g){if(!(a|b))continue;rr=__builtin_ctz(a|b);if(!((want>>rr)&1)||((live>>rr)&1))continue;}
     auto range=ds.equal_range(a);
     for(auto it=range.first;it!=range.second;++it){
      ++paired;
      assignment[g]={b|it->second,b|(a^it->second)};
      visit(g+1,rr);
      if(cut||live==want||(root>=0&&((live>>root)&1)))return;
      if((live>>rr)&1)break;
     }
    }
   }
  }
  if(d){peakD=max<L>(peakD,ds.size());if(ds.empty())return;}
 }
}
int main(){
 int ns,ms;cin>>ns>>want>>ms;
 p3[0]=1;for(int i=1;i<18;++i)p3[i]=3*p3[i-1];
 for(int i=0;i<729;++i){int v=i;for(int j=0;j<6;++j,v/=3){if(v%3==1)one[i]|=1<<j;if(v%3==2)two[i]|=1<<j;}}
 int last=0;
 for(int g=0;g<ns;++g){Stage s;cin>>s.p>>s.b;
  s.a=last;s.h=last+(s.b-last+1)/2;
  if(s.b-s.a>28||s.b<=last)return 2;
  for(int d:{0,1}){
   cin>>s.target[d].x>>s.target[d].y;s.col[d].resize(s.b);
   for(auto& c:s.col[d])cin>>c.x>>c.y;
  }
  for(int j=last;j<s.b;++j)s.shift=add(s.shift,s.col[1][j],s.p);
  last=s.b;stages.push_back(move(s));}
 assignment.resize(ns);
 deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
 visit(0,-1);
 cout<<cut<<" "<<live<<" "<<probes<<" "<<paired<<" "<<peakD<<"\n";
}
"""

def jumps(n):
    return [(int(p),n-int(p)+1) for p in reversed(list(primerange(n//2+1,n+1)))]

def job(exe,n,u,rs,js,sec):
    a=min(rs)
    assert max(rs)<js[0][1] and max(rs)-a<28
    args=[len(js),sum(1<<(r-a) for r in rs),int(1000*sec)]
    for p,b in js:
        t=n-p
        args += [p,b-a]
        for d in (0,1):
            e=(n&1)^u^d
            args.extend(sum((-1)**j*comb(t,j)*(n-2*j)**h for j in range(t+1))%p
                        if u and t<=h else 0 for h in (e,e+2))
            c=(-1)**(t&1);cols=[]
            for j in range(t,a-1,-1):
                z=(n-2*j)%p
                x=c*(z if e else 1)%p
                cols.append((x,x*z*z%p))
                c=-c*j*pow(t-j+1,-1,p)%p
            for col in reversed(cols):args.extend(col)
    res=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                       capture_output=True,timeout=sec+10,check=True)
    cut,live,work,paired,peak=map(int,res.stdout.split())
    return bool(cut),{r for r in rs if live>>(r-a)&1},work,paired,peak

def chain(n,a,depth,maxgap):
    out=[]
    for p,b in jumps(n):
        if b<=a:continue
        if b-a>depth or b-(out[-1][1] if out else a)>maxgap:break
        out.append((p,b))
    return out

cases={
 (8193,0):[1,783,784,785,2555],(8194,0):[784,785,786,2556],
 (8195,0):[1,785,786,787,789,2417,2418,2557,2573,2574,2575,2576,3869],
 (8195,1):[187,203,204,407,408,785,786,788,913,914,1249,1250,1675,1676,2417,2418,2557,2558,2573,2574,2575,2576],
 (8196,0):[188,204,205,408,409,786,791,914,915,1250,1251,1676,1677,2418,2419,2558,2559,2560,2574,2575,2576,2577,3870],
 (8196,1):[1,204,205,408,409,786,787,788,789,914,915,1250,1251,1676,1677,2418,2419,2558,2559,2574,2575,2576,2577]}
with TemporaryDirectory() as work:
    srcfile=Path(work)/"paired.cc";exe=str(Path(work)/"paired")
    srcfile.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(srcfile),"-o",exe],check=True)
    counts=[0,0,0]
    for n in (17,24,31,42,55,66):
        for u in (0,1):
            for a in range(1,n//2-2,2):
                js=chain(n,a,7,6)
                if not js:continue
                rs=list(range(a,min(a+3,js[0][1])))
                b=js[-1][1];truth=set()
                baseline=[int(u and j<n-j) for j in range(n+1)]
                for mask in range(1,1<<(2*(b-a))):
                    r=a+((mask&-mask).bit_length()-1)//2
                    if r not in rs or r in truth:continue
                    f=baseline.copy()
                    for i in range(a,b):
                        f[i]^=mask>>(2*(i-a))&1
                        f[n-i]^=mask>>(2*(i-a)+1)&1
                    # For even n the arbitrary center does not vanish mod
                    # every p in general; here p>n/2 and n-p<n/2.
                    if all(sum((-1)**j*comb(n,j)*(n-2*j)**k*f[j] for j in range(n+1))%p==0
                           for p,_ in js for k in range(4)):
                        truth.add(r)
                cut,live,*_=job(exe,n,u,rs,js,3)
                assert not cut and live==truth,(n,u,a,truth,live)
                counts[0]+=1;counts[1]+=len(live);counts[2]+=len(rs)-len(live)
    print("full_four_moment_local_oracles_jobs_positive_negative",counts,flush=True)
    pending={k:set(v) for k,v in cases.items()}
    todo=[]
    for (n,u),rs in pending.items():
        for q,(p,b) in enumerate(jumps(n)):
            before=jumps(n)[q-1][1] if q else 0
            group=sorted(r for r in rs if before<=r<b)
            if group:todo.append((b-min(group),n,u,group))
    deadline=monotonic()+228
    for length,n,u,rs in sorted(todo):
        if monotonic()>deadline-3:break
        js=chain(n,min(rs),105,27)
        if not js:continue
        cut,live,probes,paired,peak=job(exe,n,u,rs,js,min(12,deadline-monotonic()-1))
        dead=set() if cut else set(rs)-live
        pending[n,u]-=dead
        print("n",n,"unequal",u,"roots",rs,"joint_exhausted",sorted(dead),
              "local_only",sorted(live),"cutoff",cut,"probes",probes,
              "compatible_bit_assignments",paired,"peak_local_odd_vectors",peak,flush=True)
    print("unresolved_after_joint_search",{k:sorted(v) for k,v in pending.items()},flush=True)
```
