```python
import tempfile, subprocess, time
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, vstack

# Give explicit quotient representatives, not only quotient dimensions.
# In source coordinates use the ordinary dot product.  Every class has a
# unique representative in H = ker A intersect (ker J + im K)^perp over Q.
P=65521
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
        if not v:return csr_matrix((m,n),dtype=np.int32)
        i,j,z=zip(*v);M=coo_matrix((np.int32(z),(i,j)),shape=(m,n)).tocsr();M.eliminate_zeros();return M
    out={a:i for i,a in enumerate(reps(x,y))};tag={};sc={};ja=[];aa=[];bb=[]
    for d in ds:
        for a in reps(x-d[0],y-d[1]):
            l=len(sc);sc[d,a]=l
            for h in range(5):
                b=add(a,h,d);key,v=can(b,h)
                if v:ja.append((tag.setdefault(key,len(tag)),l,v))
                (c,_),v=can(b)
                if v:
                    aa.append((out[c],l,v))
                    bb.append((out[c],l,v*(b[h]//32+b[h]%32)))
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
    return A,B,J,K
src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
using namespace std;
constexpr int p=65521;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");if(!f)return 1;
 int d[3];if(fread(d,4,3,f)!=3)return 1;int m=d[0],n=d[1],nn=d[2];
 vector<int>x(nn),y(nn),z(nn),inv(p,1);
 for(auto t:{&x,&y,&z})if(fread(t->data(),4,nn,f)!=(size_t)nn)return 2;
 fclose(f);
 for(int i=2;i<p;i++)inv[i]=(p-(long long)(p/i)*inv[p%i]%p)%p;
 vector<unordered_map<int,int>>a(m);
 vector<unordered_set<int>>b(n);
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
    else if(it!=row.end()){row.erase(it);b[k].erase(h);}}
  }
  for(int h:v)if(h!=i&&a[h].size())R.emplace(a[h].size(),h);
  for(auto e:u)if(e.first!=j){auto &col=b[e.first];col.erase(i);if(col.size())C.emplace(col.size(),e.first);}
  v.clear();u.clear();
 }
 int rank=J.size(),k=n-rank,l=0;
 vector<int>Z((size_t)n*k);
 for(int j=0;j<n;j++)if(!used[j])Z[(size_t)j*k+l++]=1;
 for(int t=rank-1;t>=0;t--){int*out=Z.data()+(size_t)J[t]*k;
  for(auto e:U[t]){int*in=Z.data()+(size_t)e.first*k;
   for(int l=0;l<k;l++)if(in[l])out[l]=(out[l]+(long long)e.second*in[l])%p;}}
 FILE*g=fopen(argv[2],"wb");fwrite(&rank,4,1,g);fwrite(&det,4,1,g);
 fwrite(J.data(),4,rank,g);fwrite(Z.data(),4,Z.size(),g);fclose(g);
}
'''
with tempfile.TemporaryDirectory(prefix="g35_reps_") as tmp:
    w=Path(tmp);(w/"elim.cc").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(w/"elim.cc"),"-o",str(w/"elim")],check=True)
    def kernel(M,timeout):
        M=M.tocsr();M.eliminate_zeros();C=M.tocoo()
        with (w/"in").open("wb") as f:
            for a in ((*C.shape,C.nnz),C.row,C.col,C.data):np.asarray(a,np.int32).tofile(f)
        subprocess.run([str(w/"elim"),str(w/"in"),str(w/"out")],check=True,timeout=timeout)
        buf=np.fromfile(w/"out",np.int32);rank,det=map(int,buf[:2])
        F=np.setdiff1d(np.arange(M.shape[1]),buf[2:2+rank])
        Z=buf[2+rank:].reshape(M.shape[1],len(F)).astype(np.int64)
        assert np.array_equal(Z[F],np.eye(len(F),dtype=np.int64))
        assert not np.any((M@Z)%P)
        return rank,det,F,Z
    for x,y,t,R,RJ,D in [(8,8,1,772,1159,3),(8,8,-1,589,801,2),
                            (10,9,1,2324,4350,17),(10,9,-1,1932,3326,16)]:
        start=time.monotonic()
        A,B,J,K=make(x,y,-1,t)
        rj,dj,_,ZJ=kernel(J,10);ra,da,_,W=kernel(A.T,12)
        assert (rj,ra)==(RJ,R)
        M=vstack([A,K.T,csr_matrix(ZJ.T)],format="csr")
        try:rc,dc,F,Z=kernel(M,55)
        except subprocess.TimeoutExpired:
            print((x,y,-1,t),"representative solve timed out",flush=True);continue
        obs=W.T@((B@Z)%P)%P
        print((x,y,-1,t),"n-rank(C)",len(F),"free coordinate IDs (zero based)",F.tolist(),
              "minor residues J,A^T,C",(dj,da,dc),"nonzero first obstruction entries",
              np.count_nonzero(obs),"of",obs.size,"seconds",round(time.monotonic()-start,1),flush=True)
        assert len(F)==D and not np.any(obs)
```
