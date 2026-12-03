```python
import tempfile, subprocess, time
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix, vstack

w = Path(tempfile.mkdtemp(prefix="g35_"))
(w/"elim.cc").write_text(r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <gmpxx.h>
using namespace std;
struct F {
 static const int p=1000000007;
 int v;
 F(int x=0):v(x<0?x+p:x){}
 bool operator==(int x)const{return v==(x<0?x+p:x);}
 F operator*(F x)const{return F((long long)v*x.v%p);}
 F operator/(F x)const{F u=1;for(int e=p-2;e;e/=2,x=x*x)if(e%2)u=u*x;return *this*u;}
 F& operator-=(F x){v-=x.v;if(v<0)v+=p;return *this;}
 F& operator+=(F x){v+=x.v;if(v>=p)v-=p;return *this;}
};
template<class T> void run(FILE*f){
 int dims[3];if(fread(dims,4,3,f)!=3)exit(1);int m=dims[0],n=dims[1],nn=dims[2];
 vector<int>x(nn),y(nn),z(nn);
 if(fread(x.data(),4,nn,f)!=(size_t)nn||fread(y.data(),4,nn,f)!=(size_t)nn||fread(z.data(),4,nn,f)!=(size_t)nn)exit(2);
 vector<unordered_map<int,T>> a(m);vector<unordered_set<int>> b(n);
 set<pair<int,int>> R,C;
 for(int k=0;k<nn;k++)if(z[k]){a[x[k]].emplace(y[k],T(z[k]));b[y[k]].insert(x[k]);}
 for(int i=0;i<m;i++)if(a[i].size())R.emplace(a[i].size(),i);
 for(int j=0;j<n;j++)if(b[j].size())C.emplace(b[j].size(),j);
 int rank=0;
 while(!R.empty()){
  int I=-1,J=-1;long long best=INT64_MAX;int unit=0;
  auto see=[&](int i,int j){long long c=(a[i].size()-1)*(b[j].size()-1);
   if(c>best)return;auto &v=a[i].at(j);int u=(v==1||v==-1);
   if(c<best||u>unit||(u==unit&&make_pair(i,j)<make_pair(I,J))){best=c;I=i;J=j;unit=u;}};
  auto rr=R.begin(),cc=C.begin();for(int k=0;k<5;k++){
    if(rr!=R.end()){for(auto &z:a[rr->second])see(rr->second,z.first);++rr;}
    if(cc!=C.end()){for(int i:b[cc->second])see(i,cc->second);++cc;}
    if(!best)break;
  }
  auto &u=a[I],&v=b[J];T piv=u.at(J);
  for(auto &e:u)C.erase({(int)b[e.first].size(),e.first});
  for(int h:v)R.erase({(int)a[h].size(),h});
  for(auto &e:u)if(e.first!=J&&!(piv==1))e.second=e.second/piv;
  for(int h:v){if(h==I)continue;auto &row=a[h];T c=row.at(J);row.erase(J);
   for(auto &e:u){int k=e.first;if(k==J)continue;
     auto it=row.find(k);
     if(it==row.end()){T val(0);if(c==1)val-=e.second;else if(c==-1)val+=e.second;else val-=c*e.second;
       row.emplace(k,std::move(val));b[k].insert(h);}
     else{if(c==1)it->second-=e.second;else if(c==-1)it->second+=e.second;else it->second-=c*e.second;
       if(it->second==0){row.erase(it);b[k].erase(h);}}
   }
  }
  for(int h:v)if(h!=I&&!a[h].empty())R.emplace(a[h].size(),h);
  for(auto &e:u)if(e.first!=J){auto &col=b[e.first];col.erase(I);if(!col.empty())C.emplace(col.size(),e.first);}
  v.clear();u.clear();rank++;
 }
 printf("%d\n",rank);
}
int main(int argc,char**argv){FILE*f=fopen(argv[1],"rb");if(!f)return 1;
 if(argv[2][0]=='Q')run<mpq_class>(f);else run<F>(f);fclose(f);}
''')
subprocess.run(["g++","-std=c++17","-O3",str(w/"elim.cc"),"-lgmpxx","-lgmp","-o",str(w/"elim")],check=True)
r=(0,0,1,1,2)
@lru_cache(None)
def mons(x,y,h=0):
    if min(x,y)<0 or x+y<sum(r[h:]) or (x+y-sum(r[h:]))%3:return ()
    if h==4:return ((32*x+y,),)
    return tuple((32*i+j,)+a for i in range(x+1) for j in range((r[h]-i)%3,y+1,3)
                 for a in mons(x-i,y-j,h+1))
def make(x,y,s,t):
    perms=[((0,1,2,3,4),1),((1,0,2,3,4),s),((0,1,3,2,4),t),((1,0,3,2,4),s*t)]
    @lru_cache(None)
    def can(a,h=-1):
        keys=[(tuple(a[i] for i in p),p[h] if h!=-1 else -1) for p,_ in perms]
        k=min(keys);vs={v for z,(_,v) in zip(keys,perms) if z==k}
        return k,next(iter(vs)) if len(vs)==1 else 0
    @lru_cache(None)
    def reps(i,j):return [a for a in mons(i,j) if can(a)==((a,-1),1)]
    ds=[(n-j,j) for n in range(3,x+y-sum(r)+1,3) for j in range(n+1) if n-j<=x and j<=y]
    def add(a,h,d):return a[:h]+(a[h]+32*d[0]+d[1],)+a[h+1:]
    def mat(v,m,n):
        if not v:return coo_matrix((m,n),dtype=np.int32).tocsr()
        i,j,z=zip(*v);M=coo_matrix((np.int32(z),(i,j)),shape=(m,n)).tocsr();M.eliminate_zeros();return M
    out={a:i for i,a in enumerate(reps(x,y))};tag={};sc={};ja=[];aa=[];bb=[]
    for d in ds:
        for a in reps(x-d[0],y-d[1]):
            l=len(sc);sc[d,a]=l
            for h in range(5):
                b=add(a,h,d);k,v=can(b,h)
                if v:ja.append((tag.setdefault(k,len(tag)),l,v))
                (c,_),v=can(b)
                if v:aa.append((out[c],l,v));bb.append((out[c],l,v*(b[h]//32+b[h]%32)))
    ka=[];u=0
    for d,e in combinations(ds,2):
        for a in reps(x-d[0]-e[0],y-d[1]-e[1]):
            for f,g,sg in ((d,e,1),(e,d,-1)):
                for h in range(5):
                    (b,_),v=can(add(a,h,g))
                    if v:ka.append((sc[f,b],u,v*sg))
            u+=1
    A=mat(aa,len(out),len(sc));B=mat(bb,*A.shape);J=mat(ja,len(tag),len(sc));K=mat(ka,len(sc),u)
    assert (A@K).nnz==0
    return {'A':A,'J':J,'JK':J@K,'M':vstack([A,B]),'BK':B@K}
def rk(M,field,timeout):
    M=M.tocsr();M.eliminate_zeros();C=M.tocoo()
    with (w/"in").open("wb") as f:
        for a in ((*C.shape,C.nnz),C.row,C.col,C.data):np.asarray(a,np.int32).tofile(f)
    try:return int(subprocess.check_output([str(w/"elim"),str(w/"in"),field],timeout=timeout))
    except subprocess.TimeoutExpired:return None
start=time.monotonic()
for x,y in [(8,8),(10,9)]:
    for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        ms=make(x,y,s,t);z={}
        for name,M in ms.items():
            f='Q' if x==8 or name in ('J','JK') else 'F'
            val=rk(M,f,13 if x==10 else 12)
            if val is None and f=='Q':f='F';val=rk(M,f,6)
            z[name]=val
            print((x,y,s,t),name,f,val,"elapsed",round(time.monotonic()-start,1),flush=True)
        if all(v is not None for v in z.values()):
            print("quotient deficits (joint; constant normalized pencil):",
                  z['J']-z['A']-z['JK'],z['M']-z['A']-z['BK'],flush=True)
```
