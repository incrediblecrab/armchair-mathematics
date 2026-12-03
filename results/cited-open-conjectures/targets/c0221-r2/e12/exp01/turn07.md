```python
import tempfile, subprocess, time
from pathlib import Path
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix

# Exact weak Popov reduction over Q[q].  Each row starts with degree <=1.
# A reduction by q times a constant pivot still leaves degree <=1.
with tempfile.TemporaryDirectory(prefix="g35_popov_") as tmp:
    w=Path(tmp)
    (w/"popov.cc").write_text(r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <algorithm>
#include <numeric>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using Row=map<int,Z>;
void primitive(Row &a){
 Z g=0;
 for(auto &e:a){mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),e.second.get_mpz_t());if(g==1)return;}
 if(g>1)for(auto &e:a)mpz_divexact(e.second.get_mpz_t(),e.second.get_mpz_t(),g.get_mpz_t());
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");if(!f)return 1;int h[3];if(fread(h,4,3,f)!=3)return 2;
 int m=h[0],n=h[1],nn=h[2];if(!n||!nn){puts("0 0 0 0");return 0;}
 vector<int> ii(nn),jj(nn),aa(nn),bb(nn),counts(n),perm(n),pos(n);
 for(auto t:{&ii,&jj,&aa,&bb})if(fread(t->data(),4,nn,f)!=(size_t)nn)return 3;
 for(int k=0;k<nn;k++)counts[jj[k]]+=(bb[k]!=0)+(aa[k]!=0);
 iota(perm.begin(),perm.end(),0);
 stable_sort(perm.begin(),perm.end(),[&](int i,int j){return counts[i]>counts[j];});
 for(int j=0;j<n;j++)pos[perm[j]]=j;
 vector<Row> a(m),basis(n);
 for(int k=0;k<nn;k++){
  if(aa[k])a[ii[k]].emplace(pos[jj[k]],aa[k]);
  if(bb[k])a[ii[k]].emplace(n+pos[jj[k]],bb[k]);
 }
 stable_sort(a.begin(),a.end(),[](auto &u,auto &v){return u.size()<v.size();});
 long long steps=0;int rk=0,lin=0; size_t bits=0;
 for(auto &u:a){
  primitive(u);
  while(!u.empty()){
   int key=u.rbegin()->first;auto &v=basis[key%n];
   if(v.empty()){v.swap(u);rk++;break;}
   if(v.rbegin()->first>key){v.swap(u);key=u.rbegin()->first;}
   int vk=v.rbegin()->first;
   int shift=key-vk;if(shift!=0&&shift!=n)return 4;
   if(!shift&&u.size()<v.size())v.swap(u);
   Z x=u.rbegin()->second,y=v.rbegin()->second,g;
   mpz_gcd(g.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
   x/=g;y/=g;if(y<0){x=-x;y=-y;}
   if(y!=1)for(auto &e:u)e.second*=y;
   for(auto &e:v){
    int j=e.first+shift;auto it=u.try_emplace(j,0).first;
    mpz_submul(it->second.get_mpz_t(),x.get_mpz_t(),e.second.get_mpz_t());
    if(it->second==0)u.erase(it);
   }
   primitive(u);steps++;
  }
 }
 for(auto &v:basis)if(!v.empty()){
  lin+=v.rbegin()->first>=n;
  for(auto &e:v)bits=max(bits,mpz_sizeinbase(e.second.get_mpz_t(),2));
 }
 printf("%d %d %lld %zu\n",rk,lin,steps,bits);
}
''')
    subprocess.run(["g++","-std=c++17","-O3",str(w/"popov.cc"),"-lgmpxx","-lgmp","-o",str(w/"popov")],check=True)
    r=(0,0,1,1,2)
    perms=((0,1,2,3,4),(1,0,2,3,4),(0,1,3,2,4),(1,0,3,2,4))
    @lru_cache(None)
    def comps(k,n):
        if n==1:return ((k,),)
        return tuple((i,)+u for i in range(k+1) for u in comps(k-i,n-1))
    @lru_cache(None)
    def sheets(wt,b):
        out=[]
        def rec(i,left,top,y):
            if i==len(wt):
                if not left:
                    T=[j for j in range(len(wt)) for _ in range(wt[j]-y[j])]
                    U=[j for j in range(len(wt)) for _ in range(y[j])]
                    out.append((sum(c<<(5*j) for j,c in enumerate(y)),tuple(zip(T,U))))
                return
            for c in range(min(left,wt[i],top-(b-left))+1):
                rec(i+1,left-c,top+wt[i]-c,y+(c,))
        rec(0,b,0,())
        return tuple(out)
    @lru_cache(None)
    def expand(pairs):
        if not pairs:return {0:1}
        i,j=pairs[-1];a=1<<(5*i);b=1<<(5*j);out={}
        for k,v in expand(pairs[:-1]).items():
            out[k+b]=out.get(k+b,0)+v;out[k+a]=out.get(k+a,0)-v
        return {k:v for k,v in out.items() if v}
    def pencil(N,b,s,t):
        chars=(1,s,t,s*t);O={}
        for k in comps((N-4)//3,5):
            wt=tuple(z+3*i for z,i in zip(r,k))
            if wt[0]>wt[1] or wt[2]>wt[3]:continue
            for y,_ in sheets(wt,b):O[wt,y]=len(O)
        rr=[];cc=[];va=[];vb=[];n=0
        for d in range(3,N-3,3):
            for k in comps((N-4-d)//3,5):
                wt=tuple(z+3*i for z,i in zip(r,k))
                if wt[0]>wt[1] or wt[2]>wt[3]:continue
                maps=[]
                for h in range(5):
                    v=tuple(z+d*(j==h) for j,z in enumerate(wt))
                    for p,ch in zip(perms,chars):
                        z=tuple(v[j] for j in p)
                        if z[0]<=z[1] and z[2]<=z[3]:maps.append((p+(p[h],),ch,z,v[h]))
                for _,pairs in sheets(wt+(d,),b):
                    a={};c={}
                    for p,ch,z,e in maps:
                        pp=[(p[i],p[j]) for i,j in pairs]
                        if any(i==j for i,j in pp):continue
                        sg=ch*(-1)**sum(i>j for i,j in pp)
                        key=tuple(sorted((min(i,j),max(i,j)) for i,j in pp))
                        for y,v in expand(key).items():
                            j=O.get((z,y))
                            if j is not None:
                                a[j]=a.get(j,0)+sg*v;c[j]=c.get(j,0)+sg*v*e
                    for j,u in a.items():
                        if u or c[j]:rr.append(j);cc.append(n);va.append(u);vb.append(c[j])
                    n+=1
        return (len(O),n,len(rr)),rr,cc,va,vb
    start=time.monotonic()
    expected={(16,1):772,(16,-1):589,(19,1):2324,(19,-1):1932}
    for N in (16,19):
        for t in (1,-1):
            ranks=[]
            for b in range(N//2+1):
                data=pencil(N,b,-1,t)
                with (w/"in").open("wb") as f:
                    for z in data:np.array(z,np.int32).tofile(f)
                try:
                    result=subprocess.check_output([str(w/"popov"),str(w/"in")],timeout=6,text=True)
                    R,linear,steps,bits=map(int,result.split());ranks.append(R)
                    print((N,-1,t,b),"Q(q) rank",R,"linear pivots",linear,
                          "reductions",steps,"max pivot bits",bits,flush=True)
                except subprocess.TimeoutExpired:
                    ranks.append(None);print((N,-1,t,b),"timeout",flush=True)
            print("sector",N,-1,t,"formal",sum(ranks) if None not in ranks else ranks,
                  "classical",expected[N,t],"seconds",round(time.monotonic()-start,1),flush=True)
```
