```python
import itertools, math, time, tempfile, pathlib, subprocess
from collections import Counter
import numpy as np

# Test an explicit smaller bank: both scalars in {0,8}, every entry <=48.
# Its templates identify arbitrary permutations on a scalar-zero side,
# permutations of the four 8-residue positions on a scalar-eight side,
# and transposition. The special 0-residue position on an eight side is
# always the actual -2 label. No permutation of the group is assumed.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int pc(int m){return __builtin_popcount((unsigned)m);}
struct Side{array<int,5> v,signature;array<short,32> t{};int roles,type;};
vector<Side> sides;
vector<array<int,5>> types;
bool learned[256]{},localbank[256]{};
int pairid(int a,int b){if(a>b)swap(a,b);return b*(b+1)/2+a;}
void makebank(){
 for(int y=-1;y<5;y++)for(int a=0;a<=3;a++)for(int b=0;b<=3;b++)
 for(int c=0;c<=3;c++)for(int d=0;d<=3;d++){
   int e=(y<0?6:4)-a-b-c-d;if(e<0||e>3)continue;
   Side s{};s.v={a,b,c,d,e};s.roles=y<0?31:1<<y;
   for(int i=0;i<5;i++)s.v[i]=16*s.v[i]+(y>=0&&i!=y?8:0);
   if(*max_element(s.v.begin(),s.v.end())>48)continue;
   s.signature=s.v;
   if(y<0)sort(s.signature.begin(),s.signature.end());
   else{swap(s.signature[0],s.signature[y]);sort(s.signature.begin()+1,s.signature.end());}
   types.push_back(s.signature);
   for(int i=1;i<32;i++)s.t[i]=s.t[i&(i-1)]+s.v[__builtin_ctz(i)];
   assert(s.t[31]==96);sides.push_back(s);
 }
 sort(types.begin(),types.end());types.erase(unique(types.begin(),types.end()),types.end());
 assert(types.size()==14);
 for(auto &s:sides)s.type=lower_bound(types.begin(),types.end(),s.signature)-types.begin();
 int labeled=0;
 for(auto &s:sides)if(s.roles==31||s.roles==16)labeled++;
 cout<<"BANK "<<types.size()<<" "<<labeled<<" "<<labeled*labeled<<endl;
}
struct Box{array<signed char,1024> l{},h{};};
struct Split{short x,y,z;};
vector<Split> splits;
int rectid[1024],mask[1024],cardi[1024],opp[1024],ids,full,ns,et,dt,threes;
int bound[26],floorcap[26][76],mode;
long long nodes,closed,emptybox,opaque,frontier;
Clock::time_point deadline;
void init(Box &z,int code,int b,int max3){
 ns=pc(code);full=(1<<ns)-1;et=3*ns-b;dt=3*ns+4*b-186;threes=max3;
 assert(et>=0&&dt>=0);
 for(int h=0;h<=ns;h++){
   bound[h]=min({et,3*h,2*h+threes});
   for(int x=0;x<=3*h;x++){
     // At least max(0,x-2h) cells must have E=3. Such cells have D<=2.
     floorcap[h][x]=15*h-4*x-min(dt,3*h-max(0,x-2*h));
     if(x)assert(floorcap[h][x]<=floorcap[h][x-1]);
   }
 }
 int rmask[1024]{},n=0;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(code>>(5*i+j)&1){
   for(int a=1;a<32;a++)if(a>>i&1)for(int c=1;c<32;c++)if(c>>j&1)rmask[32*a+c]|=1<<n;
   n++;
 }
 unordered_map<int,int> idx;ids=0;
 for(int p=0;p<1024;p++){
   int m=rmask[p];
   if(!idx.count(m)){idx[m]=ids;mask[ids]=m;cardi[ids]=pc(m);ids++;}
   int i=rectid[p]=idx[m],h=cardi[i];
   z.l[i]=et-bound[ns-h];z.h[i]=bound[h];
 }
 for(int i=0;i<ids;i++){auto it=idx.find(full^mask[i]);opp[i]=it==idx.end()?-1:it->second;}
 set<array<short,3>> v;
 for(int a=1;a<32;a++)for(int b=(a-1)&a;b;b=(b-1)&a){
   int c=a^b;if(b>=c)continue;
   for(int m=1;m<32;m++)for(int d=0;d<2;d++){
     int i=rectid[d?32*m+a:32*a+m],j=rectid[d?32*m+b:32*b+m],k=rectid[d?32*m+c:32*c+m];
     if(i!=j&&i!=k)v.insert({(short)i,(short)min(j,k),(short)max(j,k)});
   }
 }
 splits.clear();for(auto s:v)splits.push_back({s[0],s[1],s[2]});
}
bool tighten(Box &z){
 for(int i=0;i<ids;i++)if(z.l[i]>z.h[i])return false;
 for(int rep=0;rep<3;rep++){
   bool changed=false;
   for(auto [i,j,k]:splits){
     int l=max<int>(z.l[i],z.l[j]+z.l[k]),h=min<int>(z.h[i],z.h[j]+z.h[k]);
     if(l>h)return false;
     int a=max<int>(z.l[j],l-z.h[k]),b=min<int>(z.h[j],h-z.l[k]);
     int c=max<int>(z.l[k],l-b),d=min<int>(z.h[k],h-a);
     if(a>b||c>d)return false;
     changed|=l!=z.l[i]||h!=z.h[i]||a!=z.l[j]||b!=z.h[j]||c!=z.l[k]||d!=z.h[k];
     z.l[i]=l;z.h[i]=h;z.l[j]=a;z.h[j]=b;z.l[k]=c;z.h[k]=d;
   }
   for(int i=0;i<ids;i++)if(opp[i]>=0){
     int j=opp[i],a=max<int>(z.l[i],et-z.h[j]),b=min<int>(z.h[i],et-z.l[j]);
     if(a>b)return false;
     changed|=a!=z.l[i]||b!=z.h[i];z.l[i]=a;z.h[i]=b;
   }
   if(!changed)break;
 }
 return true;
}
void refine(Box&z,int q){
 int m=mask[q],l=z.l[q],h=z.h[q];
 for(int i=0;i<ids;i++){
   int a=mask[i];
   z.l[i]=max({int(z.l[i]),l-bound[pc(m&~a)],et-h-bound[pc(full&~(m|a))]});
   z.h[i]=min({int(z.h[i]),h+bound[pc(a&~m)],et-l+bound[pc(a&m)]});
 }
}
int roleset(int a,int b){int m=0;for(int i=0;i<5;i++)if(a>>i&1)m|=b<<(5*i);return m;}
using Ranked=pair<int,int>;
void visit(Box z,int roles,int depth){
 if(Clock::now()>deadline){frontier++;return;}
 nodes++;
 if(!tighten(z)){emptybox++;return;}
 alignas(32) short lo[1024],hi[1024];
 for(int p=0;p<1024;p++){
   int i=rectid[p],h=cardi[i];
   lo[p]=floorcap[h][z.h[i]];hi[p]=floorcap[h][z.l[i]];
 }
 vector<Ranked> opt[2][2];
 int active[2]={};
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(roles>>(5*i+j)&1)
   active[0]|=1<<i,active[1]|=1<<j;
 for(int d=0;d<2;d++)for(int k=0;k<(int)sides.size();k++){
   auto &s=sides[k];if(!(s.roles&active[d]))continue;
   int sc=0;bool robust=true,ok=true;
   for(int i=0;i<5;i++){
     int p=d?992+(1<<i):32*(1<<i)+31,x=s.v[i];
     if(x>hi[p]){ok=false;break;}robust&=x<=lo[p];
     int diff=2*x-(hi[p]+lo[p])/2-1;sc+=diff*diff;
   }
   if(ok){opt[d][1].push_back({sc,k});if(robust)opt[d][0].push_back({sc,k});}
 }
 for(auto &d:opt)for(auto &v:d)sort(v.begin(),v.end());
 for(int pass=0;pass<2&&roles;pass++){
   int nz=0;
   for(auto [rs,ri]:opt[0][0]){
     auto &r=sides[ri];if(!pass&&r.roles!=31)continue;
     int relevant=roleset(r.roles,31)&roles;if(!relevant)continue;
     if(pass&&r.roles!=31&&depth<5&&++nz>18)break;
     alignas(32) short caps[32];fill(caps,caps+32,96);
     for(int i=1;i<32;i++)if(r.t[i])for(int j=0;j<32;j++)
       caps[j]=min<short>(caps[j],96+lo[32*i+j]-r.t[i]);
     for(auto [cs,ci]:opt[1][0]){
       auto &c=sides[ci];if(!pass&&c.roles!=31)continue;
       int cv=roleset(r.roles,c.roles)&relevant&roles;if(!cv)continue;
       int id=pairid(r.type,c.type);if(mode==1&&!learned[id])continue;
       bool fits=true;for(int j=0;j<32&&fits;j++)fits=c.t[j]<=caps[j];
       if(fits){localbank[id]=true;roles&=~cv;if(!roles)break;}
     }
     if(!roles)break;
   }
 }
 if(!roles){closed++;return;}
 int bx=-1,bv=0,best=1000000000;
 for(auto [rs,ri]:opt[0][1]){
   auto&r=sides[ri];if(!(roleset(r.roles,31)&roles))continue;
   int tested=0;
   for(auto [cs,ci]:opt[1][1]){
     auto &c=sides[ci];int cv=roleset(r.roles,c.roles)&roles;
     if(!cv||(mode==1&&!learned[pairid(r.type,c.type)]))continue;
     if(++tested>10)break;
     int cost=0,bs=-1,xx=-1,vv=0;bool ok=true;
     for(int i=1;i<32&&ok;i++)if(r.t[i])for(int j=1;j<32;j++){
       int p=32*i+j,k=r.t[i]+c.t[j]-96;
       if(k<=lo[p])continue;
       if(k>hi[p]){ok=false;break;}
       int a=rectid[p],h=cardi[a],v=z.l[a]+1;
       while(floorcap[h][v]>=k)v++;
       assert(v<=z.h[a]);
       cost+=1+max(0,k-(lo[p]+hi[p])/2)/3;
       int left=v-z.l[a],right=z.h[a]-v+1;
       int sc=100*min(left,right)/(left+right)+min(16,h);
       if(sc>bs)bs=sc,xx=a,vv=v;
     }
     if(ok&&xx>=0){int sc=cost*128/(2+pc(cv));if(sc<best)best=sc,bx=xx,bv=vv;}
   }
   if(bx>=0)break;
 }
 if(bx<0){
   int best=0;
   for(int p=0;p<1024;p++){
     int a=rectid[p],width=z.h[a]-z.l[a];if(!width)continue;
     int i=p/32,j=p%32,sc=width+12*((i==31&&pc(j)==1)||(j==31&&pc(i)==1));
     if(sc>best)best=sc,bx=a,bv=(z.l[a]+z.h[a]+1)/2;
   }
 }
 if(bx<0){opaque++;return;}
 assert(z.l[bx]<bv&&bv<=z.h[bx]);
 Box b=z;z.h[bx]=bv-1;b.l[bx]=bv;
 refine(z,bx);refine(b,bx);
 visit(z,roles,depth+1);visit(b,roles,depth+1);
}
int main(){
 makebank();int code,b,th,ms;
 while(cin>>code>>b>>th>>ms>>mode){
   if(code==-1){
     cout<<"TEMPLATES";for(int i=0;i<105;i++)if(learned[i])cout<<" "<<i;cout<<endl;continue;
   }
   Box z;init(z,code,b,th);
   fill(localbank,localbank+256,false);closed=nodes=frontier=opaque=emptybox=0;
   deadline=Clock::now()+chrono::milliseconds(ms);
   visit(z,(1<<25)-1,0);
   if(mode==0)for(int i=0;i<105;i++)learned[i]|=localbank[i];
   cout<<nodes<<" "<<closed<<" "<<emptybox<<" "<<frontier<<" "<<opaque<<" "
       <<count(localbank,localbank+105,true)<<endl;
 }
}
'''
perm=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[k]&1)<<k for k in range(5)) for m in range(32)] for p in perm])
w=32**np.arange(5)
def codes(v):return np.sort(maps[:,v],axis=1)@w
def tr(v):return tuple(sum((x>>j&1)<<i for i,x in enumerate(v)) for j in range(5))
def rows(a):return tuple((a>>(5*i))&31 for i in range(5))
def weights(n):
    ans={}
    for v in itertools.combinations_with_replacement(range(32),5):
        if sum(m.bit_count() for m in v)!=n:continue
        a=int(w@v)
        if a!=codes(v).min() or a>codes(tr(v)).min():continue
        ans[a]=sum(120//math.prod(math.factorial(k) for k in Counter(rows(int(b))).values())
                   for b in set(codes(v))|set(codes(tr(v))))
    assert sum(ans.values())==math.comb(25,n)
    return ans
ww={n:weights(n) for n in (17,18)}
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"cover.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"cover.cpp"),"-o",str(p/"cover")],check=True)
    proc=subprocess.Popen([str(p/"cover")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    print(proc.stdout.readline().strip(),flush=True)
    def ask(*args):
        proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
        out=proc.stdout.readline().strip()
        if not out:raise RuntimeError(f"cover exited {proc.poll()}")
        return out
    def run(a,b,th,ms,mode):
        return list(map(int,ask(a,b,th,ms,mode).split()))
    start=time.monotonic()
    for a in (25939439,26983655):
        r=run(a,35,2,30000,0)
        print("previously open orbit",a,"weight",ww[17][a],
              "nodes,covered,empty,frontier,opaque,templates",r,flush=True)
    done=[];unfinished=[];tot=Counter()
    for a in sorted(ww[17],key=lambda a:(-ww[17][a],a)):
        remaining=199-(time.monotonic()-start)
        if remaining<0.4:break
        r=run(a,35,17,min(4500,int(1000*remaining)),0)
        if not r[3] and not r[4]:done.append(a)
        else:unfinished.append((a,r[3],r[4]))
        tot["covered leaves"]+=r[1];tot["opaque leaves"]+=r[4]
        if (len(done)+len(unfinished))%25==0:
            print("17 unrestricted quarter support: attempted",len(done)+len(unfinished),
                  "fully proved",len(done),"seconds",round(time.monotonic()-start,1),flush=True)
    print("17 unrestricted: fully covered labeled",sum(ww[17][a] for a in done),
          "of",sum(ww[17].values()),"remaining canonical codes",sorted(set(ww[17])-set(done)),
          "unfinished (code,frontier,opaque)",unfinished,"stats",dict(tot),flush=True)
    print("17 learned template bank:",ask(-1,0,0,0,0),flush=True)
    # Use ONLY the templates already learned on 17 cells, including their
    # precisely specified label-preserving instances, with no new additions.
    done18=[]; tried18=[]
    for a in sorted(ww[18],key=lambda a:(-ww[18][a],a)):
        remaining=253-(time.monotonic()-start)
        if remaining<0.3:break
        r=run(a,35,18,min(6000,int(1000*remaining)),1)
        tried18.append((a,r[3],r[4]))
        if not r[3] and not r[4]:done18.append(a)
    print("18 b=35, fixed 17-bank, unrestricted quarter support: complete orbit codes",done18,
          "labeled",sum(ww[18][a] for a in done18),"of",sum(ww[18].values()),
          "attempts (code,frontier,opaque)",tried18,flush=True)
    proc.stdin.close();assert proc.wait()==0
```
