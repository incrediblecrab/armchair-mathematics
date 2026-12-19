```python
import itertools, math, collections, pathlib, tempfile, subprocess, time
import numpy as np

# Freeze the templates from turn 11. Test the final unrestricted 17-cell
# orbit, then reuse exactly the same bank on actual (not worst-remainder)
# capacity intervals for >=18 cells.
bank = {5,8,11,12,13,14,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,
        37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,
        59,60,61,62,63,64,65,68,70,71,72,73,74,75,76,77,79,80,81,82,83,
        84,85,86,87,88,89,90,95,96,97,98,99,100,101,102,103}

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int pc(int m){return __builtin_popcount((unsigned)m);}
struct Side{array<int,5>v,sig;array<short,32>t{};int role,typ;};
vector<Side> sides;bool bank[105]{},used[105]{};
int rid[32][32],pid[14][14];
void mkbank(){
 set<array<int,5>> all;
 for(int y=-1;y<5;y++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)
 for(int c=0;c<4;c++)for(int d=0;d<4;d++){
   int e=(y<0?6:4)-a-b-c-d;if(e<0||e>3)continue;
   Side s{};s.role=y<0?31:1<<y;s.v={a,b,c,d,e};
   for(int i=0;i<5;i++)s.v[i]=16*s.v[i]+8*(y>=0&&i!=y);
   if(*max_element(s.v.begin(),s.v.end())>48)continue;
   for(int i=1;i<32;i++)s.t[i]=s.t[i&(i-1)]+s.v[__builtin_ctz(i)];
   assert(s.t[31]==96);
   s.sig=s.v;
   if(y<0)sort(s.sig.begin(),s.sig.end());
   else{swap(s.sig[0],s.sig[y]);sort(s.sig.begin()+1,s.sig.end());}
   all.insert(s.sig);sides.push_back(s);
 }
 assert(all.size()==14);
 for(auto &s:sides)s.typ=distance(all.begin(),all.find(s.sig));
 for(int i=0;i<14;i++)for(int j=0;j<14;j++)pid[i][j]=max(i,j)*(max(i,j)+1)/2+min(i,j);
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)for(int k=0;k<5;k++)if(i>>k&1)rid[i][j]|=j<<(5*k);
 int num=0;for(auto&r:sides)if(r.role&16)for(auto&c:sides)if(c.role&16)num+=bank[pid[r.typ][c.typ]];
 cout<<"bank "<<count(bank,bank+105,true)<<" templates "<<num<<" labeled ordered pairs"<<endl;
}
struct Box{array<short,1024> l{},h{};};
int ids,masks[1024],rect[1024],opp[1024],hh[1024],full,n,bt,dt,et,boundv[26],mode;
int cap[26][352],rowbit[25],colbit[25],edge[25],third,fix[25];
vector<array<short,3>> splits;
long long nodes,closed,emptyb,opaque,frontier;
bool printed;Clock::time_point deadline;
void init(Box&z,int code,int b,int mod){
 mode=mod;n=pc(code);bt=b;et=3*n-b;dt=3*n+4*b-186;full=(1<<n)-1;
 third=n;
 assert(dt>=0);
 for(int h=0;h<=n;h++){
   int ue=min(et,3*h);
   auto loss=[&](int x){return 4*x+min(dt,3*h-max(0,x-2*h));};
   boundv[h]=mode?min({15*n-186,14*h,loss(ue)}):ue;
   for(int x=0;x<=boundv[h];x++)cap[h][x]=15*h-(mode?x:loss(x));
 }
 int rm[1024]{},k=0;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(code>>(5*i+j)&1){
   rowbit[k]=1<<i;colbit[k]=1<<j;
   for(int a=1;a<32;a++)if(a>>i&1)for(int c=1;c<32;c++)if(c>>j&1)rm[32*a+c]|=1<<k;
   k++;
 }
 map<int,int> idx;ids=0;int total=mode?15*n-186:et;
 for(int p=0;p<1024;p++){
   int m=rm[p];if(!idx.count(m)){idx[m]=ids;masks[ids]=m;hh[ids++]=pc(m);}
   int a=rect[p]=idx[m],h=hh[a];z.h[a]=boundv[h];z.l[a]=total-boundv[n-h];
 }
 for(int j=0;j<n;j++)edge[j]=idx.at(1<<j);
 for(int i=0;i<ids;i++){auto it=idx.find(full^masks[i]);opp[i]=it==idx.end()?-1:it->second;}
 set<array<short,3>> v;
 for(int a=1;a<32;a++)for(int b=(a-1)&a;b;b=(b-1)&a){
   int c=a^b;if(b>=c)continue;
   for(int j=1;j<32;j++)for(int d=0;d<2;d++){
     int x=rect[d?32*j+a:32*a+j],y=rect[d?32*j+b:32*b+j],t=rect[d?32*j+c:32*c+j];
     if(x!=y&&x!=t)v.insert({(short)x,(short)min(y,t),(short)max(y,t)});
   }
 }
 splits.assign(v.begin(),v.end());
}
bool close(Box& z){
 int total=mode?15*n-186:et;
 for(int i=0;i<ids;i++)if(z.l[i]>z.h[i])return false;
 for(int it=0;it<3;it++){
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
     int j=opp[i],a=max<int>(z.l[i],total-z.h[j]),b=min<int>(z.h[i],total-z.l[j]);
     if(a>b)return false;
     changed|=a!=z.l[i]||b!=z.h[i];z.l[i]=a;z.h[i]=b;
   }
   if(mode){
     // For a true cap loss f=15-M, floor(f/4) totals et exactly.
     int a=0,b=0;for(int j=0;j<n;j++){int q=edge[j];a+=z.l[q]/4;b+=z.h[q]/4;}
     if(a>et||b<et)return false;
     for(int j=0;j<n;j++){
       int q=edge[j],l=max<int>(z.l[q],4*(et-b+z.h[q]/4));
       int h=min<int>(z.h[q],4*(et-a+z.l[q]/4)+3);
       if(l>h)return false;
       changed|=l!=z.l[q]||h!=z.h[q];z.l[q]=l;z.h[q]=h;
     }
   }
   if(!changed)break;
 }
 return true;
}
void refine(Box&z,int q){
 int m=masks[q],l=z.l[q],h=z.h[q],tot=mode?15*n-186:et;
 for(int i=0;i<ids;i++){
   int a=masks[i];
   z.l[i]=max({int(z.l[i]),l-boundv[pc(m&~a)],tot-h-boundv[pc(full&~(m|a))]});
   z.h[i]=min({int(z.h[i]),h+boundv[pc(a&~m)],tot-l+boundv[pc(a&m)]});
 }
}
void visit(Box z,int roles,int dep){
 if(Clock::now()>deadline){frontier++;return;}
 nodes++;
 if(!close(z)){emptyb++;return;}
 alignas(32) short lo[1024],hi[1024];
 for(int p=0;p<1024;p++){int i=rect[p];lo[p]=cap[hh[i]][z.h[i]];hi[p]=cap[hh[i]][z.l[i]];}
 vector<pair<int,int>> opt[2][2];int active[2]{};
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(roles>>(5*i+j)&1)active[0]|=1<<i,active[1]|=1<<j;
 for(int s=0;s<2;s++)for(int k=0;k<(int)sides.size();k++){
   auto &v=sides[k];if(!(v.role&active[s]))continue;
   int sc=0;bool robust=true,ok=true;
   for(int j=0;j<5;j++){
     int p=s?992+(1<<j):32*(1<<j)+31,val=v.v[j];
     if(val>hi[p]){ok=false;break;}robust&=val<=lo[p];
     int diff=2*val-(lo[p]+hi[p])/2-1;sc+=diff*diff;
   }
   if(ok){opt[s][1].push_back({sc,k});if(robust)opt[s][0].push_back({sc,k});}
 }
 for(auto &d:opt)for(auto &a:d)sort(a.begin(),a.end());
 for(int pass=0;pass<2&&roles;pass++){
   int nz=0;
   for(auto [rs,ri]:opt[0][0]){
     auto &r=sides[ri];if(!pass&&r.role!=31)continue;
     int pp=roles&rid[r.role][31];if(!pp)continue;
     if(pass&&r.role!=31&&dep<5&&++nz>18)break;
     short caps[32];fill(caps,caps+32,96);
     for(int i=1;i<32;i++)if(r.t[i])for(int j=0;j<32;j++)caps[j]=min<short>(caps[j],96+lo[32*i+j]-r.t[i]);
     for(auto [cs,ci]:opt[1][0]){
       auto &c=sides[ci];if(!pass&&c.role!=31)continue;
       int g=pid[r.typ][c.typ],cv=pp&roles&rid[r.role][c.role];if(!cv||!bank[g])continue;
       bool fits=true;for(int j=0;j<32&&fits;j++)fits=c.t[j]<=caps[j];
       if(fits){used[g]=true;roles&=~cv;if(!roles)break;}
     }
     if(!roles)break;
   }
 }
 if(!roles){closed++;return;}
 int bx=-1,bv=0,best=1000000000;
 for(auto [rs,ri]:opt[0][1]){
   auto&r=sides[ri];if(!(roles&rid[r.role][31]))continue;
   int tested=0;
   for(auto [cs,ci]:opt[1][1]){
     auto&c=sides[ci];int cv=roles&rid[r.role][c.role];
     if(!cv||!bank[pid[r.typ][c.typ]])continue;
     if(++tested>10)break;
     int cost=0,bs=-1,xx=-1,vv=0;bool possible=true;
     for(int i=1;i<32&&possible;i++)if(r.t[i])for(int j=1;j<32;j++){
       int p=32*i+j,k=r.t[i]+c.t[j]-96;if(k<=lo[p])continue;
       if(k>hi[p]){possible=false;break;}
       int a=rect[p],h=hh[a],v=mode?15*h-k+1:z.l[a]+1;
       if(!mode)while(cap[h][v]>=k)v++;
       assert(z.l[a]<v&&v<=z.h[a]);
       cost+=1+max(0,k-(hi[p]+lo[p])/2)/3;
       int left=v-z.l[a],right=z.h[a]-v+1;
       int s=100*min(left,right)/(left+right)+min(16,h);
       if(s>bs)bs=s,xx=a,vv=v;
     }
     if(possible&&xx>=0){
       int val=cost*128/(2+pc(cv));if(val<best)best=val,bx=xx,bv=vv;
     }
   }
   if(bx>=0)break;
 }
 if(bx<0){
   int best=0;
   for(int p=0;p<1024;p++){
     int a=rect[p],w=z.h[a]-z.l[a];if(!w)continue;
     int i=p/32,j=p%32,sc=w+12*((i==31&&pc(j)==1)||(j==31&&pc(i)==1));
     if(sc>best)best=sc,bx=a,bv=(z.h[a]+z.l[a]+1)/2;
   }
 }
 if(bx<0){
   opaque++;
   if(!printed){printed=true;cout<<"FIXED "<<mode<<" "<<roles;
     for(int j=0;j<n;j++)cout<<" "<<z.l[edge[j]];cout<<endl;}
   return;
 }
 Box b=z;z.h[bx]=bv-1;b.l[bx]=bv;refine(z,bx);refine(b,bx);
 visit(z,roles,dep+1);visit(b,roles,dep+1);
}
int main(){
 int k;while(cin>>k&&k>=0)bank[k]=true;
 mkbank();
 int code,b,mod,ms;
 while(cin>>code>>b>>mod>>ms){
   Box z;init(z,code,b,mod);printed=false;nodes=closed=emptyb=frontier=opaque=0;
   fill(used,used+105,false);deadline=Clock::now()+chrono::milliseconds(ms);
   visit(z,(1<<25)-1,0);
   cout<<"OUT "<<nodes<<" "<<closed<<" "<<emptyb<<" "<<frontier<<" "<<opaque<<" "<<count(used,used+105,true)<<endl;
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
        ans[a]=sum(120//math.prod(math.factorial(k) for k in collections.Counter(rows(int(b))).values())
                   for b in set(codes(v))|set(codes(tr(v))))
    assert sum(ans.values())==math.comb(25,n)
    return ans
ww=weights(18)
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"cover.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"cover.cpp"),"-o",str(p/"cover")],check=True)
    proc=subprocess.Popen([str(p/"cover")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    proc.stdin.write(" ".join(map(str,sorted(bank)))+" -1\n");proc.stdin.flush()
    print(proc.stdout.readline().strip(),flush=True)
    def run(a,mod,ms):
        proc.stdin.write(f"{a} 35 {mod} {ms}\n");proc.stdin.flush()
        while True:
            l=proc.stdout.readline().strip()
            if not l:raise RuntimeError("cover process exited")
            if l.startswith("OUT "):return list(map(int,l.split()[1:]))
            print("orbit",a,l,flush=True)
    start=time.monotonic()
    r=run(25939439,0,35000)
    print("last unrestricted 17 orbit 25939439 (weight 7200), nodes/covered/empty/frontier/opaque/templates",r,
          "all 1081575 covered:",r[3]==r[4]==0,flush=True)
    # First test representative low- and high-weight orbits, then the
    # remainder. A frontier contributes nothing to the proved count.
    order=sorted(ww,key=lambda a:(ww[a],a))
    order=order[:8]+order[-4:]+order[8:-4]
    done=[];tried=0;fixed=0
    for a in order:
        remain=int((250-time.monotonic()+start)*1000)
        if remain<350:break
        r=run(a,1,min(4500,remain));tried+=1;fixed+=r[4]
        if r[3]==r[4]==0:done.append(a)
        print("18",a,ww[a],r,flush=True)
    print("18 unrestricted b=35: fixed 17-bank fully covered",sum(ww[a] for a in done),
          "of",sum(ww.values()),"complete orbit codes",done,"tried",tried,"fixed uncovered leaves",fixed)
    proc.stdin.close();assert proc.wait()==0
```
