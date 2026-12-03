```python
import itertools, math, collections, tempfile, pathlib, subprocess, time
import numpy as np

# Canonicalization is used ONLY with pairs whose two scalars are zero.
# Those pairs stay admissible under arbitrary row/column permutations.
perm=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[i]&1)<<i for i in range(5)) for m in range(32)] for p in perm])
w=32**np.arange(5)
def codes(v): return np.sort(maps[:,v],axis=1)@w
def tr(v): return tuple(sum((v[i]>>j&1)<<i for i in range(5)) for j in range(5))
def rows(a): return tuple((a>>(5*i))&31 for i in range(5))
rep=set()
for v in itertools.combinations_with_replacement(range(32),5):
    if sum(m.bit_count() for m in v)!=17: continue
    a=int(codes(v).min())
    if a==int(w@v): rep.add(min(a,int(codes(tr(v)).min())))
weights={}
for a in sorted(rep):
    v=rows(a)
    orb=set(codes(v))|set(codes(tr(v)))
    weights[a]=sum(120//math.prod(math.factorial(k) for k in collections.Counter(rows(int(b))).values()) for b in orb)
assert len(rep)==128 and sum(weights.values())==math.comb(25,17)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using B=std::array<short,1024>;
struct Box {B l{},h{};};
int n[1024], code, weight, limit, nodes, solved, open, deepest;
set<pair<int,int>> bank;
vector<array<int,32>> T;
int pc(int i){return __builtin_popcount((unsigned)i);}
int at(int i,int j){return 32*i+j;}
bool close(Box& z){
  auto& l=z.l;auto& h=z.h;
  for(int it=0;it<4;++it){
    bool ch=false;
    for(int dir=0;dir<2;dir++)for(int a=1;a<32;a++)for(int b=(a-1)&a;b;b=(b-1)&a){
      int c=a^b;if(b>=c)continue;
      int x=dir?a:32*a,y=dir?b:32*b,t=dir?c:32*c, step=dir?32:1;
      for(int k=0;k<32;k++,x+=step,y+=step,t+=step){
        int p=max<int>(l[x],l[y]+l[t]),q=min<int>(h[x],h[y]+h[t]);
        if(p>q)return false;
        int pl=max<int>(l[y],p-h[t]),ql=min<int>(h[y],q-l[t]);
        int pt=max<int>(l[t],p-ql),qt=min<int>(h[t],q-pl);
        if(pl>ql||pt>qt)return false;
        ch|=p!=l[x]||q!=h[x]||pl!=l[y]||ql!=h[y]||pt!=l[t]||qt!=h[t];
        l[x]=p;h[x]=q;l[y]=pl;h[y]=ql;l[t]=pt;h[t]=qt;
      }
    }
    for(int i=1;i<31;i++)for(int j=1;j<31;j++){
      int x=at(i,j),o=1023-x, r=at(i,31),c=at(31,j);
      int p=max<int>(l[x],l[r]+l[c]-186+l[o]),q=min<int>(h[x],h[r]+h[c]-186+h[o]);
      if(p>q)return false;
      ch|=p!=l[x]||q!=h[x]; l[x]=p;h[x]=q;
    }
    if(!ch)break;
  }
  return true;
}
bool ok(const Box&z,int r,int c,int &x,int &v){
  // Precomputed row/column subset sums in units of 16. For a failed
  // pair return one undecided cut, preferring a nearly balanced split.
  int score=-10000; x=-1;
  for(int i=1;i<32;i++)if(T[r][i])for(int j=1;j<32;j++){
    int k=16*(T[r][i]+T[c][j]-6),a=at(i,j);
    if(k<=z.l[a])continue;
    if(k>z.h[a]){x=-2;return false;}
    int s=min(k-z.l[a],z.h[a]-k+1);
    if(s>score){score=s;x=a;v=k;}
  }
  return x==-1;
}
struct Opt {int id,s;};
vector<Opt> options(const Box&z,bool col,bool robust){
  vector<Opt> out;
  for(int r=0;r<(int)T.size();r++){
    int s=0;bool good=true;
    for(int k=0;k<5;k++){
      int x=col?at(31,1<<k):at(1<<k,31),v=16*T[r][1<<k];
      if(v>(robust?z.l[x]:z.h[x])){good=false;break;}
      int d=4*v-z.l[x]-z.h[x];s+=d*d;
    }
    if(good)out.push_back({r,s});
  }
  sort(out.begin(),out.end(),[](Opt a,Opt b){return a.s!=b.s?a.s<b.s:a.id<b.id;});
  return out;
}
void visit(Box z,int dep){
  deepest=max(deepest,dep);
  if(nodes>=limit){open++;return;}
  nodes++;
  if(!close(z))return;
  auto rr=options(z,false,true),cc=options(z,true,true);
  int bx=-1,bv=0,x,v;
  for(auto r:rr)for(auto c:cc){
    if(ok(z,r.id,c.id,x,v)){
      bank.insert({r.id,c.id}); solved++;return;
    }
    if(bx<0&&x>=0){bx=x;bv=v;}
  }
  // With insufficient guaranteed vertex capacity, split at a demand
  // threshold. No untested branch is counted as a covered support.
  if(rr.empty()||cc.empty()){
    int best=-1;
    for(int side=0;side<2;side++)if((side?cc:rr).empty())
      for(int k=0;k<5;k++){
        int a=side?at(31,1<<k):at(1<<k,31);
        for(int p=16;p<=z.h[a];p+=16)if(p>z.l[a]){
          int s=min(p-z.l[a],z.h[a]-p+1);
          if(s>best){best=s;bx=a;bv=p;}
        }
      }
  }
  if(bx<0){
    auto r2=options(z,false,false),c2=options(z,true,false);
    for(auto r:r2){for(auto c:c2){
      if(ok(z,r.id,c.id,x,v)){cerr<<"inconsistent candidate lists";exit(2);}
      if(x>=0){bx=x;bv=v;break;}
    }if(bx>=0)break;}
  }
  if(bx<0){open++;return;} // Relaxed box blocks all scalar-zero pairs.
  assert(z.l[bx]<bv&&bv<=z.h[bx]);
  Box high=z;high.l[bx]=bv;z.h[bx]=bv-1;
  visit(high,dep+1); visit(z,dep+1);
}
int main(int argc,char**argv){
 limit=atoi(argv[1]);
 for(int a=0;a<=6;a++)for(int b=0;b<=6-a;b++)for(int c=0;c<=6-a-b;c++)for(int d=0;d<=6-a-b-c;d++){
   int m[]={a,b,c,d,6-a-b-c-d};array<int,32> t{};
   for(int i=0;i<32;i++)for(int j=0;j<5;j++)if(i>>j&1)t[i]+=m[j];
   T.push_back(t);
 }
 while(cin>>code>>weight){
   Box z;
   for(int i=0;i<32;i++)for(int j=0;j<32;j++){
     int cnt=0;for(int k=0;k<5;k++)if(i>>k&1)cnt+=pc(((code>>(5*k))&31)&j);
     int x=at(i,j);n[x]=cnt;
     // M=15S-4E-D, sum E=16, sum D=5. At most two E=3.
     auto upperloss=[](int h){return min({69,14*h,4*min({16,3*h,2*h+2})+min(5,3*h)});};
     z.l[x]=max(cnt,15*cnt-upperloss(cnt));
     z.h[x]=15*cnt-max(0,69-upperloss(17-cnt));
   }
   nodes=solved=open=deepest=0;bank.clear();
   visit(z,0);
   cout<<code<<" "<<weight<<" "<<nodes<<" "<<solved<<" "<<open<<" "<<deepest<<" "<<bank.size()<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=pathlib.Path(td)
    (path/"cover.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"cover.cpp"),"-o",str(path/"cover")],check=True)
    data="".join(f"{a} {v}\n" for a,v in weights.items())
    start=time.monotonic()
    p=subprocess.Popen([str(path/"cover"),"1800"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    p.stdin.write(data);p.stdin.close()
    records=[]
    try:
        for line in p.stdout:
            r=list(map(int,line.split()));records.append(r)
            if len(records)%16==0: print("processed",len(records),"complete",sum(x[4]==0 for x in records),"seconds",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>235: break
    finally:
        if p.poll() is None: p.terminate()
        p.wait()
    proved=[r for r in records if r[4]==0]
    print("fully proved canonical codes:",[r[0] for r in proved])
    print("fully proved labeled supports",sum(r[1] for r in proved),"of",sum(weights.values()))
    print("nodes, robust covered leaves, unresolved leaves",np.sum([r[2:5] for r in records],axis=0).tolist())
    print("first 10 records (code, weight, nodes, robust leaves, open leaves, depth, distinct canonical pairs)",records[:10])
```
