```python
import itertools, math, collections, pathlib, tempfile, subprocess, time
import numpy as np

# Branch on quarter-loss cut thresholds, not on all 17 individual caps.
# At every leaf try to cover all 25 placements of the two -2 labels using
# just scalars 0 and 8. Such a cover works for all placements of -1 as well.
# All five residue-loss units are quantified simultaneously.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
const int ALL=(1<<25)-1;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ub(int h){return min({16,3*h,2*h+2});}
struct Side {array<int,5> v;array<short,32> t{};int roles;};
vector<Side> sides;
struct Box {array<signed char,1024> l,h;};
int masks[1024],base[1024],id[1024],ids,full=(1<<17)-1;
struct Cut {short a,b,c;}; vector<Cut> spl;
int repmask[1024],other[1024]; // representative rectangle and its complement if rectangular
long long nodes,good,emptybox,open,opaque,attempt[3];int depth;
set<pair<int,int>> bank;
clk::time_point endtime;
int limit;
void init(int code,Box& z){
 int n=0;
 fill(masks,masks+1024,0);
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(code>>(5*i+j)&1){
   for(int a=0;a<32;a++)if(a>>i&1)for(int b=0;b<32;b++)if(b>>j&1)masks[32*a+b]|=1<<n;
   n++;
 }
 assert(n==17);
 vector<int> lookup(1<<17,-1);ids=0;
 for(int k=0;k<1024;k++){
   int m=masks[k],h=pc(m);base[k]=15*h-min(5,3*h);
   if(lookup[m]<0){lookup[m]=ids;repmask[ids++]=m;}
   id[k]=lookup[m];
   z.h[id[k]]=ub(h);z.l[id[k]]=16-ub(17-h);
 }
 for(int i=0;i<ids;i++)other[i]=lookup[full^repmask[i]];
 // Exact equalities between rectangle loss sums. Duplicated rectangles
 // share one bound, even if they have different vertex-mask descriptions.
 set<array<int,3>> uniq;
 for(int a=1;a<32;a++)for(int b=(a-1)&a;b;b=(b-1)&a){
   int c=a^b;if(b>=c)continue;
   for(int d=1;d<32;d++)for(int side=0;side<2;side++){
     int x=id[side?32*d+a:32*a+d],y=id[side?32*d+b:32*b+d],t=id[side?32*d+c:32*c+d];
     if(x!=y && x!=t)uniq.insert({x,min(y,t),max(y,t)});
   }
 }
 spl.clear();
 for(auto v:uniq)spl.push_back({(short)v[0],(short)v[1],(short)v[2]});
}
bool close(Box& z){
 for(int iter=0;iter<3;iter++){
   bool change=false;
   for(auto [a,b,c]:spl){
     int l=max<int>(z.l[a],z.l[b]+z.l[c]),h=min<int>(z.h[a],z.h[b]+z.h[c]);
     if(l>h)return false;
     int lb=max<int>(z.l[b],l-z.h[c]),hb=min<int>(z.h[b],h-z.l[c]);
     int lc=max<int>(z.l[c],l-hb),hc=min<int>(z.h[c],h-lb);
     if(lb>hb || lc>hc)return false;
     change|=(l!=z.l[a]||h!=z.h[a]||lb!=z.l[b]||hb!=z.h[b]||lc!=z.l[c]||hc!=z.h[c]);
     z.l[a]=l;z.h[a]=h;z.l[b]=lb;z.h[b]=hb;z.l[c]=lc;z.h[c]=hc;
   }
   for(int i=0;i<ids;i++)if(other[i]>=0){
     int j=other[i],l=max<int>(z.l[i],16-z.h[j]),h=min<int>(z.h[i],16-z.l[j]);
     if(l>h)return false;
     change|=l!=z.l[i]||h!=z.h[i]; z.l[i]=l;z.h[i]=h;
   }
   if(!change)break;
 }
 return true;
}
void refine(Box&z,int x){
 int m=repmask[x],lo=z.l[x],hi=z.h[x];
 for(int i=0;i<ids;i++){
   int u=repmask[i];
   // With a bound on E(m), tighten every other rectangle and its complement.
   int l=max({int(z.l[i]),lo-ub(pc(m&~u)),16-hi-ub(pc(full&~(m|u)))});
   int h=min({int(z.h[i]),hi+ub(pc(u&~m)),16-lo+ub(pc(u&m))});
   z.l[i]=l;z.h[i]=h;
 }
}
struct Ranked{int side,score;};
void search(Box z,int roles,int dep){
 if(open && (nodes>=limit||clk::now()>endtime)){open++;return;}
 if(nodes>=limit||clk::now()>endtime){open++;return;}
 nodes++;depth=max(depth,dep);
 for(int i=0;i<ids;i++)if(z.l[i]>z.h[i]){emptybox++;return;}
 if(!close(z)){emptybox++;return;}
 alignas(32) short low[1024],mid[1024],high[1024];
 for(int k=0;k<1024;k++){
   int a=id[k];low[k]=base[k]-4*z.h[a];high[k]=base[k]-4*z.l[a];
   mid[k]=(low[k]+high[k])/2;
 }
 vector<Ranked> opts[2][2];
 int active[2]={0,0};
 for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(roles>>(5*a+b)&1)
   active[0]|=1<<a,active[1]|=1<<b;
 for(int side=0;side<2;side++)for(int i=0;i<(int)sides.size();i++){
   auto &s=sides[i];if(!(s.roles&active[side]))continue;
   int score=0;bool ok=true,rob=true;
   for(int j=0;j<5;j++){
     int k=side?992+(1<<j):32*(1<<j)+31;
     int v=s.v[j];if(v>high[k]){ok=false;break;}rob&=v<=low[k];
     int d=2*v-mid[k]-1;score+=d*d;
   }
   if(ok){opts[side][1].push_back({i,score});if(rob)opts[side][0].push_back({i,score});}
 }
 for(auto& side:opts)for(auto& o:side)
   sort(o.begin(),o.end(),[](auto a,auto b){return a.score!=b.score?a.score<b.score:a.side<b.side;});
 int bx=-1,bv=0;bool guide=false;
 // form the set of roles a margin pair covers
 auto covered=[](int x,int y){int m=0;for(int a=0;a<5;a++)if(x>>a&1)m|=y<<(5*a);return m;};
 // All robust successes are rigorous. For speed, limit the number of row
 // margins inspected in the nonzero class on coarse nodes only.
 for(int pass=0;pass<2 && roles;pass++){
   int nonzero=0;
   for(auto rr:opts[0][0]){
     auto &r=sides[rr.side];if(!pass&&r.roles!=31)continue;
     int possible=covered(r.roles,31)&roles;if(!possible)continue;
     if(pass && r.roles!=31 && dep<5 && ++nonzero>18)break;
     alignas(32) short caps[32];
     for(int j=0;j<32;j++)caps[j]=96;
     for(int i=1;i<32;i++)if(r.t[i])
       for(int j=0;j<32;j++)caps[j]=min<short>(caps[j],96+low[32*i+j]-r.t[i]);
     for(auto cc:opts[1][0]){
       auto &c=sides[cc.side];if(!pass&&c.roles!=31)continue;
       int cover=covered(r.roles,c.roles)&possible&roles;if(!cover)continue;
       bool fits=true;for(int j=0;j<32 && fits;j++)fits=c.t[j]<=caps[j];
       if(fits){bank.insert({rr.side,cc.side});roles&=~cover;attempt[pass]++;if(!roles)break;}
     }
     if(!roles)break;
   }
 }
 if(!roles){good++;return;}
 // Try candidate pairs against the optimistic caps, then branch on a cut
 // of the pair with the fewest independent ways of failing. Both children
 // are always explored. Ordering and truncating this heuristic is harmless.
 int best=1000000000;
 for(auto rr:opts[0][1]){
   auto&r=sides[rr.side];if(!(covered(r.roles,31)&roles))continue;
   int tested=0;
   for(auto cc:opts[1][1]){
     auto &c=sides[cc.side];int cv=covered(r.roles,c.roles)&roles;
     if(!cv)continue;
     if(++tested>10)break;
     int cost=0,bs=-1,xx=-1,vv=0;bool ok=true;
     for(int i=1;i<32 && ok;i++)if(r.t[i])for(int j=1;j<32;j++){
       int p=32*i+j,a=id[p],need=r.t[i]+c.t[j]-96;
       if(need<=low[p])continue;
       if(need>high[p]){ok=false;break;}
       int v=(base[p]-need)/4+1; // first loss at which this cut fails
       assert(z.l[a]<v && v<=z.h[a]);
       cost+=1+max(0,need-mid[p])/3;
       int left=v-z.l[a],right=z.h[a]-v+1;
       int s=100*min(left,right)/(left+right)+min(16,pc(repmask[a]));
       if(s>bs){bs=s;xx=a;vv=v;}
     }
     if(ok && xx>=0){
       int val=cost*128/(2+pc(cv));
       if(val<best){best=val;bx=xx;bv=vv;}
     }
   }
   if(++attempt[2],bx>=0)break;
 }
 if(bx<0){
   // Try a vertex threshold first; if none, halve the widest interval.
   int widest=0;
   for(int p=0;p<1024;p++){
     int a=id[p],width=z.h[a]-z.l[a];if(!width)continue;
     int i=p/32,j=p%32;
     int score=width+((i==31&&pc(j)==1)||(j==31&&pc(i)==1)?12:0);
     if(score>widest){widest=score;bx=a;bv=(z.l[a]+z.h[a]+1)/2;}
   }
 }
 if(bx<0){opaque++;return;} // a fixed E not certified by the restricted bank
 Box other=z;z.h[bx]=bv-1;other.l[bx]=bv;
 refine(z,bx);refine(other,bx);
 search(z,roles,dep+1);search(other,roles,dep+1);
}
int main(int argc,char**argv){
 for(int y=-1;y<5;y++)for(int a=0;a<=6;a++)for(int b=0;b<=6-a;b++)
 for(int c=0;c<=6-a-b;c++)for(int d=0;d<=6-a-b-c;d++){
   int e=(y<0?6:4)-a-b-c-d;if(e<0)continue;
   Side s{{a,b,c,d,e},{},y<0?31:1<<y};
   for(int i=0;i<5;i++)s.v[i]=16*s.v[i]+(y>=0&&y!=i?8:0);
   for(int i=0;i<32;i++)for(int j=0;j<5;j++)if(i>>j&1)s.t[i]+=s.v[j];
   assert(s.t[31]==96);sides.push_back(s);
 }
 int code,wt,secs;
 while(cin>>code>>wt>>secs>>limit){
   Box z{};init(code,z);bank.clear();nodes=good=open=emptybox=opaque=depth=0;
   fill(attempt,attempt+3,0);endtime=clk::now()+chrono::seconds(secs);
   search(z,ALL,0);
   cout<<code<<" "<<wt<<" "<<nodes<<" "<<good<<" "<<emptybox<<" "<<open<<" "<<opaque<<" "
       <<bank.size()<<" "<<depth<<" "<<attempt[0]<<" "<<attempt[1]<<endl;
 }
}
'''
perm=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[k]&1)<<k for k in range(5)) for m in range(32)] for p in perm])
w=32**np.arange(5)
def codes(v):return np.sort(maps[:,v],axis=1)@w
def tr(v):return tuple(sum((x>>j&1)<<i for i,x in enumerate(v)) for j in range(5))
def rows(a):return tuple((a>>(5*i))&31 for i in range(5))
weights={}
for v in itertools.combinations_with_replacement(range(32),5):
    if sum(m.bit_count() for m in v)!=17:continue
    a=int(w@v)
    if a!=codes(v).min() or a>codes(tr(v)).min():continue
    weights[a]=sum(120//math.prod(math.factorial(k) for k in collections.Counter(rows(int(b))).values())
                   for b in set(codes(v))|set(codes(tr(v))))
old={16227559,16231655,16233831,16235747,16235815,18333159,18333166,20430055,
     16236001,17284591,24622443,20430247}
assert sum(weights[a] for a in old)==47025
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"q.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"q.cpp"),"-o",str(p/"q")],check=True)
    order=sorted(set(weights)-old,key=lambda a:(-weights[a],a))
    start=time.monotonic();done=[];tot=collections.Counter()
    print("code weight nodes covered-leaves empty-leaves frontier fixed-E-uncovered bank depth zero-hits mixed-hits",flush=True)
    for i,a in enumerate(order):
        remain=int(255-time.monotonic()+start)
        if remain<2:break
        sec=min(remain,14 if i<2 else 5)
        out=subprocess.check_output([str(p/"q")],input=f"{a} {weights[a]} {sec} 350000\n",text=True)
        rec=list(map(int,out.split()))
        if rec[5]==rec[6]==0:done.append(a)
        tot["fixed-E without robust 0/8 cover"]+=rec[6]
        tot["covered leaves"]+=rec[3]
        print(*rec,flush=True)
    print("new complete",done,"cumulative labeled count",47025+sum(weights[a] for a in done),dict(tot))
```
