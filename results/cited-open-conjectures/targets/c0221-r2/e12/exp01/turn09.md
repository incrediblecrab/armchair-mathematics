```python
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, hstack

# Work in free coordinates of ker A.  There is no need to intersect with
# the orthogonal complement of a large space to obtain quotient representatives.
p = 65521
r = (0, 0, 1, 1, 2)

@lru_cache(None)
def mon(x, y, h=0):
    if min(x,y)<0 or x+y<sum(r[h:]) or (x+y-sum(r[h:]))%3:
        return ()
    if h==4:
        return ((32*x+y,),)
    return tuple((32*i+j,)+u for i in range(x+1) for j in range((r[h]-i)%3,y+1,3)
                 for u in mon(x-i,y-j,h+1))

def matrices(x,y,t):
    perms=(((0,1,2,3,4),1),((1,0,2,3,4),-1),((0,1,3,2,4),t),((1,0,3,2,4),-t))
    @lru_cache(None)
    def canon(a,h=-1):
        keys=[(tuple(a[i] for i in g),g[h] if h!=-1 else -1) for g,_ in perms]
        k=min(keys); signs={v for z,(_,v) in zip(keys,perms) if z==k}
        return k, next(iter(signs)) if len(signs)==1 else 0
    @lru_cache(None)
    def reps(i,j):
        return tuple(a for a in mon(i,j) if canon(a)==((a,-1),1))
    ds=[(n-j,j) for n in range(3,x+y-3,3) for j in range(n+1) if n-j<=x and j<=y]
    def add(a,h,d):
        return a[:h]+(a[h]+32*d[0]+d[1],)+a[h+1:]
    def mat(entries,m,n):
        if not entries:return csr_matrix((m,n),dtype=np.int32)
        i,j,v=zip(*entries)
        M=coo_matrix((np.int32(v),(i,j)),shape=(m,n)).tocsr()
        M.eliminate_zeros()
        return M
    out={a:i for i,a in enumerate(reps(x,y))};sc={};tag={}
    aa=[];bb=[];jj=[];kk=[]
    for d in ds:
        for a in reps(x-d[0],y-d[1]):
            l=len(sc);sc[d,a]=l
            for h in range(5):
                b=add(a,h,d)
                z,v=canon(b,h)
                if v:jj.append((tag.setdefault(z,len(tag)),l,v))
                (c,_),v=canon(b)
                if v:
                    aa.append((out[c],l,v))
                    bb.append((out[c],l,v*(b[h]//32+b[h]%32)))
    k=0
    for d,e in combinations(ds,2):
        for a in reps(x-d[0]-e[0],y-d[1]-e[1]):
            for f,g,sg in ((d,e,1),(e,d,-1)):
                for h in range(5):
                    (b,_),v=canon(add(a,h,g))
                    if v:kk.append((sc[f,b],k,sg*v))
            k+=1
    A=mat(aa,len(out),len(sc));B=mat(bb,*A.shape)
    J=mat(jj,len(tag),len(sc));K=mat(kk,len(sc),k)
    assert (A@K).nnz==0
    return A,B,J,K

cpp=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <set>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
using namespace std;
constexpr int p=65521;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");if(!f)return 1;
 int d[3];if(fread(d,4,3,f)!=3)return 2;int m=d[0],n=d[1],nn=d[2];
 vector<int>x(nn),y(nn),z(nn),inv(p,1);
 for(auto t:{&x,&y,&z})if(fread(t->data(),4,nn,f)!=(size_t)nn)return 3;
 for(int k=2;k<p;k++)inv[k]=p-(long long)(p/k)*inv[p%k]%p;
 vector<unordered_map<int,int>>a(m);vector<unordered_set<int>>b(n);
 set<pair<int,int>>R,C;
 for(int k=0;k<nn;k++){int v=(z[k]%p+p)%p;if(v){a[x[k]][y[k]]=v;b[y[k]].insert(x[k]);}}
 for(int i=0;i<m;i++)if(a[i].size())R.emplace(a[i].size(),i);
 for(int j=0;j<n;j++)if(b[j].size())C.emplace(b[j].size(),j);
 vector<vector<pair<int,int>>>U;vector<int>I,J;vector<bool>used(n);
 int det=1;
 while(!R.empty()){
  int i=-1,j=-1;long long best=INT64_MAX;
  auto see=[&](int h,int k){long long c=(a[h].size()-1)*(b[k].size()-1);
   if(c<best||(c==best&&make_pair(h,k)<make_pair(i,j))){best=c;i=h;j=k;}};
  auto rr=R.begin(),cc=C.begin();for(int k=0;k<5;k++){
   if(rr!=R.end()){for(auto e:a[rr->second])see(rr->second,e.first);++rr;}
   if(cc!=C.end()){for(int h:b[cc->second])see(h,cc->second);++cc;}
   if(!best)break;}
  auto &u=a[i];auto &v=b[j];int piv=u.at(j),iv=inv[piv];det=(long long)det*piv%p;
  I.push_back(i);J.push_back(j);used[j]=true;U.emplace_back();
  for(auto &e:u){C.erase({(int)b[e.first].size(),e.first});
   if(e.first!=j){e.second=(long long)e.second*iv%p;U.back().emplace_back(e.first,p-e.second);}}
  for(int h:v)R.erase({(int)a[h].size(),h});
  for(int h:v){if(h==i)continue;auto &row=a[h];int c=row.at(j);row.erase(j);
   for(auto e:u){int k=e.first;if(k==j)continue;auto it=row.find(k);
    int val=((it==row.end()?0:it->second)-(long long)c*e.second)%p;
    if(val<0)val+=p;
    if(val){if(it!=row.end())it->second=val;else{row.emplace(k,val);b[k].insert(h);}}
    else if(it!=row.end()){row.erase(it);b[k].erase(h);}}}
  for(int h:v)if(h!=i&&a[h].size())R.emplace(a[h].size(),h);
  for(auto e:u)if(e.first!=j){auto &col=b[e.first];col.erase(i);if(col.size())C.emplace(col.size(),e.first);}
  v.clear();u.clear();
 }
 vector<int>F;
 if(argc==3){for(int j=0;j<n;j++)if(!used[j])F.push_back(j);}
 else for(int t=3;t<argc;t++){int j=atoi(argv[t]);if(j>=0){if(j>=n||used[j])return 4;F.push_back(j);}}
 int rk=I.size(),k=F.size();
 vector<int>Z((size_t)n*k);
 if(k){for(int j=0;j<k;j++)Z[(size_t)F[j]*k+j]=1;
  for(int t=rk-1;t>=0;t--){int*out=Z.data()+(size_t)J[t]*k;
   for(auto e:U[t]){int*in=Z.data()+(size_t)e.first*k;
    for(int l=0;l<k;l++)if(in[l])out[l]=(out[l]+(long long)e.second*in[l])%p;}}}
 FILE*g=fopen(argv[2],"wb");fwrite(&rk,4,1,g);fwrite(&det,4,1,g);fwrite(&k,4,1,g);
 fwrite(I.data(),4,rk,g);fwrite(J.data(),4,rk,g);fwrite(Z.data(),4,Z.size(),g);fclose(g);
}
'''
with tempfile.TemporaryDirectory(prefix="g35_free_") as tmp:
    w=Path(tmp);(w/"elim.cc").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(w/"elim.cc"),"-o",str(w/"elim")],check=True)
    def eliminate(M,free=None):
        M=M.tocsr();M.eliminate_zeros();C=M.tocoo()
        with (w/"in").open("wb") as f:
            for a in ((*C.shape,C.nnz),C.row,C.col,C.data):
                np.asarray(a,np.int32).tofile(f)
        args=[] if free is None else list(map(str,free)) or ["-1"]
        subprocess.run([str(w/"elim"),str(w/"in"),str(w/"out"),*args],check=True,timeout=40)
        a=np.fromfile(w/"out",np.int32);rk,det,k=map(int,a[:3])
        I=a[3:3+rk];C=a[3+rk:3+2*rk];Z=a[3+2*rk:].reshape(M.shape[1],k)
        if k:
            assert not np.any((M@Z.astype(np.int64))%p)
        return I,C,Z,det
    for x,y,t,R,RJ,D in [(8,8,1,772,1159,3),(8,8,-1,589,801,2),
                            (10,9,1,2324,4350,17),(10,9,-1,1932,3326,16)]:
        st=time.monotonic();A,B,J,K=matrices(x,y,t)
        I,C,_,da=eliminate(A,[])
        F=np.setdiff1d(np.arange(A.shape[1]),C)
        IJ,CJ,ZJ,dj=eliminate(J)
        assert len(C)==R and len(CJ)==RJ
        L=hstack([K[F,:],csr_matrix(ZJ[F,:])],format="csr")
        U,_,_,dl=eliminate(L,[])
        ids=F[np.setdiff1d(np.arange(len(F)),U)]
        assert len(ids)==D
        I2,C2,Z,_=eliminate(A,ids)
        assert np.array_equal(I2,I) and np.array_equal(C2,C)
        assert np.array_equal(Z[ids],np.eye(D,dtype=np.int32))
        _,_,W,_=eliminate(A.T)
        obs=W.T.astype(np.int64)@((B@Z.astype(np.int64))%p)%p
        assert not np.any(obs)
        print((x,y,-1,t),"quotient basis source IDs",ids.tolist(),
              "ordered pivot residues A,J,L",(da,dj,dl),"rank(L)",len(U),
              "obstruction matrix",obs.shape,"all zero mod",p,
              "seconds",round(time.monotonic()-st,2),flush=True)
```
