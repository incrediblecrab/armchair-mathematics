```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
from sympy import primerange, isprime
import subprocess

# The four order-(n-3) difference rows are another rational basis of the
# four child tests. At n=8193 their primitive integer normalization matters.
n=8193
p=n-2
assert isprime(p)
m=n-3
c=1
res=set()
for k in range(m+1):
    res.add(((-1)**(k&1)*c)%p)
    c=c*(m-k)//(k+1)
assert res=={1} and m+1==p
print("n",n,"difference_order",m,"window_starts",[0,1,2,3],
      "window_lengths",m+1,"signed_coefficient_residues_mod",p,sorted(res),
      "possible_Boolean_window_counts",[0,p],
      "overlap_forces_constant_SIZE_EXHAUSTED",flush=True)

# For the wide first joins, use a dense membership bitset and a compact
# rank directory. Store the codes grouped by residue, not hash chains.
# The large sequential streams can then discard absent residues by one
# bit test, and no row of the next join is built before it is needed.
src=r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;
struct P{int x,y;};
P add(P a,P b,int p){int x=a.x+b.x,y=a.y+b.y;return {x>=p?x-p:x,y>=p?y-p:y};}
P neg(P a,int p){return {a.x?p-a.x:0,a.y?p-a.y:0};}
U key(P x,int p){return x.x*p+x.y;}
struct Part{int k;U div,mod;vector<P> tab;};
struct S{
 int p,a,b,h;bool ready=false,dense=false;
 vector<P> c;vector<Part> parts;vector<L> occ;vector<U> rank,off,code;
 vector<pair<U,U>> sparse;
};
U p3[21],want,live;
L probes,matched,allocated;
bool cut;
chrono::steady_clock::time_point deadline;
vector<S> ss;vector<U> codes;vector<pair<int,int>> seg;
vector<P> sums(S& s,int a,int b){
 vector<P> v(p3[b-a]);
 for(int j=a;j<b;++j){int k=p3[j-a];for(int i=0;i<2*k;++i)v[i+k]=add(v[i],s.c[j],s.p);}
 return v;
}
inline U rid(S& s,U k){
 U j=k>>6; L mask=(1ULL<<(k&63))-1;
 return s.rank[j]+__builtin_popcountll(s.occ[j]&mask);
}
void prepare(int g){
 S& s=ss[g];if(s.ready)return;s.ready=true;
 for(int k=0;k<2*g;++k)for(int j=seg[k].first;j<seg[k].second;j+=6){
  int b=min(seg[k].second,j+6);
  s.parts.push_back({k,p3[j-seg[k].first],p3[b-j],sums(s,j,b)});
 }
 U N=p3[s.h-s.a];s.dense=N>=100000;
 U W=(U(s.p*s.p)+63)/64;
 L need=s.dense?12ULL*W+8ULL*N+4:8ULL*N;
 if(allocated+need+12ULL*N>390000000){cut=true;return;}allocated+=need;
 auto v=sums(s,s.a,s.h);
 if(!s.dense){
  s.sparse.reserve(N);
  for(U i=0;i<N;++i)s.sparse.emplace_back(key(v[i],s.p),i);
  sort(s.sparse.begin(),s.sparse.end());return;
 }
 s.occ.assign(W,0);s.rank.resize(W);
 for(P x:v){U k=key(x,s.p);s.occ[k>>6]|=1ULL<<(k&63);}
 U total=0;
 for(U i=0;i<W;++i){s.rank[i]=total;total+=__builtin_popcountll(s.occ[i]);}
 s.off.assign(total+1,0);s.code.resize(N);
 for(P x:v)++s.off[rid(s,key(x,s.p))];
 U sum=0;for(U i=0;i<total;++i){sum+=s.off[i];s.off[i]=sum;}s.off[total]=N;
 for(U i=0;i<N;++i){U j=rid(s,key(v[i],s.p));s.code[--s.off[j]]=i;}
}
void visit(int,int);
void accepted(int g,int r,U i,U w){
 S& s=ss[g];
 if(!g){
  U z=i;r=0;if(!z){z=w;r=s.h;}
  if(!z)return;
  while(z%3==0){++r;z/=3;}
  if(r>=32||!((want>>r)&1)||((live>>r)&1))return;
 }
 ++matched;codes[2*g]=i;codes[2*g+1]=w;visit(g+1,r);
}
void stream(int g,int r,int j,P z,U w){
 if(cut||live==want||(r>=0&&((live>>r)&1)))return;
 S& s=ss[g];
 if(j<s.b){
  U f=p3[j-s.h];P c=s.c[j];
  stream(g,r,j+1,z,w);z=add(z,c,s.p);stream(g,r,j+1,z,w+f);
  stream(g,r,j+1,add(z,c,s.p),w+2*f);return;
 }
 if(!(++probes&65535)&&chrono::steady_clock::now()>=deadline){cut=true;return;}
 U k=key(neg(z,s.p),s.p);
 if(s.dense){
  if(!(s.occ[k>>6]>>(k&63)&1))return;
  U h=rid(s,k);
  for(U i=s.off[h];i<s.off[h+1];++i){
   accepted(g,r,s.code[i],w);if(cut||live==want||(r>=0&&((live>>r)&1)))return;
  }
 }else{
  auto it=lower_bound(s.sparse.begin(),s.sparse.end(),make_pair(k,U(0)));
  for(;it!=s.sparse.end()&&it->first==k;++it){
   accepted(g,r,it->second,w);if(cut||live==want||(r>=0&&((live>>r)&1)))return;
  }
 }
}
void visit(int g,int r){
 if(g==(int)ss.size()){live|=U(1)<<r;return;}
 prepare(g);if(cut)return;
 S& s=ss[g];P z={0,0};
 for(auto& t:s.parts)z=add(z,t.tab[(codes[t.k]/t.div)%t.mod],s.p);
 stream(g,r,s.h,z,0);
}
int main(){
 int ns,ms;cin>>ns>>want>>ms;
 p3[0]=1;for(int i=1;i<=20;++i)p3[i]=p3[i-1]*3;
 int last=0;
 for(int g=0;g<ns;++g){S s;int h;cin>>s.p>>s.b>>h;
  s.a=last;s.h=last+h;if(h>15||s.b-s.h>20||s.h>s.b)return 2;
  s.c.resize(s.b);for(auto& x:s.c)cin>>x.x>>x.y;
  seg.push_back({last,s.h});seg.push_back({s.h,s.b});
  last=s.b;ss.push_back(move(s));}
 codes.resize(ns*2);deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
 visit(0,-1);cout<<cut<<" "<<live<<" "<<probes<<" "<<matched<<"\n";
}
"""

def jumps(n):
    return [(int(p),n-int(p)+1) for p in reversed(list(primerange(n//2+1,n+1)))]

def chain(n,a,D):
    js=[]
    for p,b in jumps(n):
        if b<=a:continue
        if b-a>D or (js and b-js[-1][1]>26):break
        js.append((p,b))
    return js

def job(exe,n,u,rs,js,sec):
    a=min(rs);e=(n&1)^u
    mask=sum(1<<(r-a) for r in rs)
    assert max(rs)<js[0][1] and max(rs)-a<32
    args=[len(js),mask,int(sec*1000)]
    last=a
    for g,(p,b) in enumerate(js):
        t=n-p
        assert not u or t>e+2  # both baseline moments are zero modulo p
        w=b-last
        h=min(15,(w+1)//2 if not g else min(13,w))
        assert w-h<=20 and p*p<2**31
        args.extend([p,b-a,h])
        c=(-1)**(t&1);cols=[]
        for j in range(t,a-1,-1):
            z=(n-2*j)%p
            x=c*(z if e else 1)%p
            cols.append((x,x*z*z%p))
            c=-c*j*pow(t-j+1,-1,p)%p
        for xy in reversed(cols):args.extend(xy)
        last=b
    result=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                          capture_output=True,check=True,timeout=sec+10)
    cut,live,probes,hits=map(int,result.stdout.split())
    return bool(cut),{r for r in rs if live>>(r-a)&1},probes,hits

cases={
 (8195,0):{1,2417,2418,2573,2574,2575,2576,3869},
 (8195,1):{203,204,407,408,913,914,1249,1250,1675,1676,2417,2418,2573,2574,2575,2576},
 (8196,0):{204,205,408,409,914,915,1250,1251,1676,1677,2418,2419,2574,2575,2576,2577,3870},
 (8196,1):{1,204,205,408,409,914,915,1250,1251,1676,1677,2418,2419,2574,2575,2576,2577}}
with TemporaryDirectory() as work:
    srcfile=Path(work)/"dense.cc";exe=str(Path(work)/"dense")
    srcfile.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(srcfile),"-o",exe],check=True)
    tested=positive=negative=0
    for n in (31,42,55,66):
        for u in (0,1):
            for a in range(5,n//2-2,3):
                js=chain(n,a,9)
                if not js:continue
                rs=list(range(a,min(a+3,js[0][1])))
                true=set()
                for x in product((0,1,2),repeat=js[-1][1]-a):
                    r=next((a+i for i,v in enumerate(x) if v),None)
                    if r not in rs or r in true:continue
                    e=(n&1)^u
                    if all(sum(v*(-1)**j*comb(n,j)*(n-2*j)**h for j,v in enumerate(x,a))%p==0
                           for h in (e,e+2) for p,_ in js):
                        true.add(r)
                cut,live,*_=job(exe,n,u,rs,js,2)
                assert not cut and live==true
                tested+=1;positive+=len(live);negative+=len(rs)-len(live)
    # Force the dense lookup path on the same small, fully enumerated oracles.
    denseexe=str(Path(work)/"densecontrol")
    srcfile.write_text(src.replace("s.dense=N>=100000","s.dense=true"))
    subprocess.run(["c++","-std=c++17","-O3",str(srcfile),"-o",denseexe],check=True)
    for n in (31,42,55,66):
        for u in (0,1):
            for a in range(5,n//2-2,3):
                js=chain(n,a,9)
                if not js:continue
                rs=list(range(a,min(a+3,js[0][1])))
                assert job(exe,n,u,rs,js,2)==job(denseexe,n,u,rs,js,2)
    print("dense_and_sparse_oracle_jobs",tested,"positive",positive,"negative",negative,flush=True)
    deadline=monotonic()+240
    tasks=[]
    for (n,u),roots in cases.items():
        prev=0
        for p,b in jumps(n):
            rs=sorted(r for r in roots if prev<=r<b and r!=1)
            if rs:tasks.append((b-min(rs),n,u,rs))
            prev=b
    for length,n,u,rs in sorted(tasks):
        if monotonic()>deadline-3:break
        js=chain(n,min(rs),105)
        if length>35:continue
        sec=min(60,deadline-monotonic()-1)
        cut,live,probes,hits=job(exe,n,u,rs,js,sec)
        dead=set() if cut else set(rs)-live
        cases[n,u]-=dead
        print("n",n,"unequal",u,"roots",rs,"excluded",sorted(dead),"local_only",sorted(live),
              "cutoff",cut,"probes",probes,"matching_prefixes",hits,flush=True)
    print("remaining_first_deviations",{k:sorted(v) for k,v in cases.items()},flush=True)
```
