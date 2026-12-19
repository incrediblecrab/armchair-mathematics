```python
import os, tempfile, subprocess, time, sys, math
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix
from fractions import Fraction

w=Path(tempfile.mkdtemp(prefix="g35_"))
src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <set>
using namespace std;
using Row=unordered_map<int,int>;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb"); int H[3]; if(!f||fread(H,4,3,f)!=3)return 1;
 int m=H[0],n=H[1],nn=H[2],p=atoi(argv[3]);
 vector<int>x(nn),y(nn),z(nn);fread(x.data(),4,nn,f);fread(y.data(),4,nn,f);fread(z.data(),4,nn,f);fclose(f);
 vector<Row>a(m),b(n);set<pair<int,int>>R,C;
 for(int k=0;k<nn;k++){int v=(z[k]%p+p)%p;if(v){a[x[k]][y[k]]=v;b[y[k]][x[k]]=v;}}
 for(int i=0;i<m;i++)if(a[i].size())R.emplace(a[i].size(),i);
 for(int j=0;j<n;j++)if(b[j].size())C.emplace(b[j].size(),j);
 vector<vector<pair<int,int>>> U;vector<int>I,J;vector<bool>used(n);
 long long det=1;auto pw=[&](long long a,int e){long long t=1;for(;e;e>>=1,a=a*a%p)if(e&1)t=t*a%p;return t;};
 while(!R.empty()){
  int i=-1,j=-1;long long best=INT64_MAX;
  auto see=[&](int h,int k){long long sc=(a[h].size()-1)*(b[k].size()-1);
   if(sc<best||(sc==best&&make_pair(h,k)<make_pair(i,j))){i=h;j=k;best=sc;}};
  auto rr=R.begin(),cc=C.begin();
  for(int t=0;t<4;t++){if(rr!=R.end()){for(auto e:a[rr->second])see(rr->second,e.first);++rr;}
    if(cc!=C.end()){for(auto e:b[cc->second])see(e.first,cc->second);++cc;}if(!best)break;}
  auto &u=a[i],&v=b[j];int piv=u.at(j);long long inv=pw(piv,p-2);
  det=det*piv%p;I.push_back(i);J.push_back(j);used[j]=true;U.emplace_back();
  for(auto e:u){C.erase({(int)b[e.first].size(),e.first});
    if(e.first!=j)U.back().emplace_back(e.first,(p-inv*e.second%p)%p);}
  for(auto e:v)R.erase({(int)a[e.first].size(),e.first});
  for(auto e:v){int h=e.first;if(h==i)continue;auto &row=a[h];row.erase(j);
   long long fac=inv*e.second%p;
   for(auto z:u){int k=z.first;if(k==j)continue;auto it=row.find(k);
    int val=((it==row.end()?0:it->second)-fac*z.second)%p;if(val<0)val+=p;
    if(val){row[k]=val;b[k][h]=val;}else if(it!=row.end()){row.erase(it);b[k].erase(h);}}
  }
  for(auto e:v)if(e.first!=i&&a[e.first].size())R.emplace(a[e.first].size(),e.first);
  for(auto e:u)if(e.first!=j){auto &col=b[e.first];col.erase(i);if(col.size())C.emplace(col.size(),e.first);}
  u.clear();v.clear();
 }
 int k=n-J.size(); printf("%d %lld %d\n",(int)J.size(),det,k);fflush(stdout);
 FILE*g=fopen(argv[2],"wb");int r=J.size();fwrite(&r,4,1,g);fwrite(I.data(),4,r,g);fwrite(J.data(),4,r,g);
 vector<int>Z((size_t)n*k);int h=0;
 for(int j=0;j<n;j++)if(!used[j])Z[(size_t)j*k+h++]=1;
 for(int t=r-1;t>=0;t--){int *out=Z.data()+(size_t)J[t]*k;
  for(auto e:U[t]){int *in=Z.data()+(size_t)e.first*k;
   for(int l=0;l<k;l++)if(in[l])out[l]=(out[l]+(long long)e.second*in[l])%p;}}
 fwrite(Z.data(),4,Z.size(),g);fclose(g);
}
'''
(w/"r.cc").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(w/"r.cc"),"-o",str(w/"r")],check=True)
r=(0,0,1,1,2)
@lru_cache(None)
def mons(x,y,h=0):
    if min(x,y)<0 or x+y<sum(r[h:]) or (x+y-sum(r[h:]))%3:return ()
    if h==4:return ((32*x+y,),)
    return tuple((32*i+j,)+a for i in range(x+1) for j in range((r[h]-i)%3,y+1,3)
                 for a in mons(x-i,y-j,h+1))
def mats(x,y,s,t):
    perms=[((0,1,2,3,4),1),((1,0,2,3,4),s),((0,1,3,2,4),t),((1,0,3,2,4),s*t)]
    @lru_cache(None)
    def can(a,h=-1):
        ks=[(tuple(a[i] for i in p),p[h] if h!=-1 else -1) for p,_ in perms]
        k=min(ks); vs={v for z,(_,v) in zip(ks,perms) if z==k}
        return k,next(iter(vs)) if len(vs)==1 else 0
    @lru_cache(None)
    def reps(i,j):return [a for a in mons(i,j) if can(a)==((a,-1),1)]
    ds=[(n-j,j) for n in range(3,x+y-3,3) for j in range(n+1) if n-j<=x and j<=y]
    def add(a,h,d):return a[:h]+(a[h]+32*d[0]+d[1],)+a[h+1:]
    def mat(v,m,n):
        if not v:return coo_matrix((m,n),dtype=np.int32).tocsr()
        i,j,z=zip(*v); M=coo_matrix((np.int32(z),(i,j)),shape=(m,n)).tocsr();M.eliminate_zeros();return M
    out={a:i for i,a in enumerate(reps(x,y))};tag={}; sc={};ja=[];aa=[];bb=[]
    for d in ds:
        for a in reps(x-d[0],y-d[1]):
            l=len(sc);sc[d,a]=l
            for h in range(5):
                b=add(a,h,d); k,v=can(b,h)
                if v:ja.append((tag.setdefault(k,len(tag)),l,v))
                (c,_),v=can(b)
                if v:
                    aa.append((out[c],l,v));bb.append((out[c],l,v*(b[h]//32+b[h]%32)))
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
    M=J@K;M.eliminate_zeros()
    return A,B,J,M

p=1000000007
@lru_cache(None)
def rat(v):
    if abs(v)<=20000:return v,1
    a,b=p,v%p;c,d=0,1
    while b>math.isqrt(p//2):
        q=a//b;a,b=b,a-q*b;c,d=d,c-q*d
    if not d or abs(d)>math.isqrt(p//2):raise ValueError()
    return (b,d) if d>0 else (-b,-d)
def rank(M,timeout):
    M=M.tocsr();C=M.tocoo()
    with (w/"in").open("wb") as f:
        for a in ((*C.shape,C.nnz),C.row,C.col,C.data):np.asarray(a,np.int32).tofile(f)
    proc=subprocess.run([str(w/"r"),str(w/"in"),str(w/"out"),str(p)],timeout=timeout,check=True,capture_output=True,text=True)
    rr,det,k=map(int,proc.stdout.split());buf=np.fromfile(w/"out",np.int32)
    assert buf[0]==rr
    Z=buf[1+2*rr:].reshape(M.shape[1],k);Z=np.where(Z>p//2,Z-p,Z)
    ok=0
    norm=int(np.asarray(abs(M).sum(axis=1)).max(initial=0))
    for z in Z.T:
        try:
            vs,back=np.unique(z,return_inverse=True)
            fr=[rat(int(v)) for v in vs];D=math.lcm(*(d for _,d in fr))
            vals=[n*(D//d) for n,d in fr]
            if norm*max(map(abs,vals))>=2**63:continue
            if not np.any(M@np.asarray(vals,np.int64)[back]):ok+=1
        except ValueError:pass
    return rr,det,k,ok
for x,y,s,t in [(8,8,s,t) for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]]+[(10,9,-1,-1)]:
    A,B,J,JK=mats(x,y,s,t)
    ans=[]
    for name,M in [('A',A.T),('J',J),('JK',JK),('A1',(A+B).T)]:
        st=time.monotonic()
        try:
            z=rank(M,18)
            print((x,y,s,t),name,'(rank mod p, ordered pivot det, nullity, verified rational null vectors)',z,'sec',round(time.monotonic()-st,2),flush=True)
            ans.append(z[0])
        except subprocess.TimeoutExpired:
            print((x,y,s,t),name,'timeout',flush=True);ans.append(None)
    if None not in ans[:3]:print("quotient mod p",ans[1]-ans[0]-ans[2],flush=True)
```
