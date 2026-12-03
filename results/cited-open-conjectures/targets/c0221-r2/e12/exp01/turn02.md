```python
from pathlib import Path
import subprocess, time, numpy as np
from scipy.sparse import load_npz
w=Path("/tmp/g35_rel_5shxnoj9")
(w/"rank.cc").write_text(r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <unordered_map>
#include <set>
using namespace std;
using Row=unordered_map<int,int>;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb"); int dim[3]; if(!f || fread(dim,4,3,f)!=3)return 1;
 int m=dim[0],n=dim[1],nnz=dim[2],p=argc>3?atoi(argv[3]):65521;
 vector<int> ii(nnz),jj(nnz),vv(nnz),inv(p,1);
 fread(ii.data(),4,nnz,f); fread(jj.data(),4,nnz,f); fread(vv.data(),4,nnz,f); fclose(f);
 for(int i=2;i<p;i++)inv[i]=(p-(long long)(p/i)*inv[p%i]%p)%p;
 vector<Row> a(m),b(n);
 set<pair<int,int>> R,C;
 for(int k=0;k<nnz;k++){
   int v=(vv[k]%p+p)%p;if(!v)continue;
   a[ii[k]][jj[k]]=v;b[jj[k]][ii[k]]=v;
 }
 for(int i=0;i<m;i++)if(a[i].size())R.emplace(a[i].size(),i);
 for(int j=0;j<n;j++)if(b[j].size())C.emplace(b[j].size(),j);
 FILE*g=fopen(argv[2],"wb");int r=0,det=1,maxmin=0; long long ops=0;
 while(!R.empty()){
   int I=-1,J=-1; long long best=INT64_MAX;
   auto cand=[&](int i,int j){long long cost=(a[i].size()-1)*(b[j].size()-1);
      if(cost<best || (cost==best && make_pair(i,j)<make_pair(I,J))){best=cost;I=i;J=j;}};
   auto rr=R.begin(), cc=C.begin();
   for(int t=0;t<6;t++){
     if(rr!=R.end()){for(auto e:a[rr->second])cand(rr->second,e.first);++rr;}
     if(cc!=C.end()){for(auto e:b[cc->second])cand(e.first,cc->second);++cc;}
     if(!best)break;
   }
   const auto &u=a[I], &v=b[J]; int piv=u.at(J);
   int o[3]={I,J,piv};fwrite(o,4,3,g);
   det=(long long)det*piv%p;r++;ops+=best;maxmin=max(maxmin,(int)min(u.size(),v.size()));
   for(auto e:u)C.erase({(int)b[e.first].size(),e.first});
   for(auto e:v)R.erase({(int)a[e.first].size(),e.first});
   for(auto e:v){
     int i=e.first;if(i==I)continue;
     int fac=(long long)e.second*inv[piv]%p;
     auto &row=a[i];row.erase(J);
     for(auto z:u){
       int j=z.first;if(j==J)continue;
       auto it=row.find(j);
       int nv=((it==row.end()?0:it->second)-(long long)fac*z.second)%p;
       if(nv<0)nv+=p;
       if(nv){row[j]=nv;b[j][i]=nv;}
       else if(it!=row.end()){row.erase(it);b[j].erase(i);}
     }
   }
   for(auto e:v)if(e.first!=I && a[e.first].size())R.emplace(a[e.first].size(),e.first);
   for(auto e:u)if(e.first!=J){auto &col=b[e.first];col.erase(I);
                              if(col.size())C.emplace(col.size(),e.first);}
   a[I].clear();b[J].clear();
 }
 fclose(g);
 printf("%d %d %d %lld\n",r,det,maxmin,ops);
}
''')
subprocess.run(["g++","-std=c++17","-O3","-o",str(w/"rank"),str(w/"rank.cc")],check=True)
(w/"runrank.py").write_text(r'''
from pathlib import Path
import numpy as np,subprocess
from scipy.sparse import load_npz
root=Path(__file__).parent
def run(path,name,mat=None,timeout=40,p=65521):
    file=path/(name+".bin")
    if not file.exists() or mat is not None:
        M=(mat if mat is not None else load_npz(path/(name+".npz"))).tocoo()
        with open(file,"wb") as f:
            for a in ((*M.shape,M.nnz),M.row,M.col,M.data):
                np.asarray(a,dtype=np.int32).tofile(f)
    res=subprocess.run([str(root/"rank"),str(file),str(path/(name+".piv")),str(p)],
                       capture_output=True,text=True,timeout=timeout,check=True)
    return tuple(map(int,res.stdout.split()))
''')
import sys
sys.path.insert(0,str(w))
from runrank import run
for xy in [(8,8),(10,9)]:
    for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        path=w/("%d_%d_%+d_%+d"%(*xy,s,t))
        ans={}
        for name in ("A","J","JK","A1"):
            start=time.monotonic()
            mat=(load_npz(path/"A.npz")+load_npz(path/"B.npz")) if name=="A1" else None
            try:
                ans[name]=run(path,name,mat,timeout=11 if xy==(10,9) else 25)
                print(xy,(s,t),name,ans[name],"sec",round(time.monotonic()-start,2),flush=True)
            except subprocess.TimeoutExpired:
                print(xy,(s,t),name,"timeout",flush=True)
        if all(z in ans for z in ("A","J","JK")):
            print("quotient mod 65521",ans["J"][0]-ans["A"][0]-ans["JK"][0],flush=True)
```
