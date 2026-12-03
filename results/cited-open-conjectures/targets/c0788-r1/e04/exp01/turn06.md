```python
import itertools as it, subprocess, tempfile, shutil
from pathlib import Path

# An orbit here is only for the histogram of one fiber in a *chosen common*
# direction. Independent dilations are restored before declaring a survivor.
rows=[]
for m in range(1,9):
    seen=set()
    for h in it.product(range(6),repeat=5):
        if sum(h)!=m or h in seen: continue
        def rot(q,t): return q[t:]+q[:t]
        def dil(q,a): return tuple(q[(i*a)%5] for i in range(5))
        seen.update(rot(dil(h,a),t) for a in range(1,5) for t in range(5))
        q=max(rot(h,t) for t in range(5))
        # One translate per dilation is enough; retain its actual mask.
        ori=[]; trans=set()
        for a in range(1,5):
            H=dil(q,a)
            if H not in trans:
                ori.append(H);trans.update(rot(H,t) for t in range(5))
        rows.append(f"{m} {len(ori)}")
        for H in ori:
            D={(0,0):0}
            for y,c in enumerate(H):
                E={}
                for (j,b),w in D.items():
                    for u in range(c+1):
                        key=j+u,(b+y*u)%5
                        E[key]=max(E.get(key,-1),min(4,w+u*(c-u)))
                D=E
            # Verify the one-row restricted-sum width used above directly.
            vals=[D.get((j,b),-1) for j in range(m+1) for b in range(5)]
            rows.append(" ".join(map(str,[*H,*vals])))
for mask in range(1,32):
    xs=[x for x in range(5) if mask>>x&1]
    for j in range(len(xs)+1):
        assert len({sum(c)%5 for c in it.combinations(xs,j)})>=min(5,1+j*(len(xs)-j))

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<int,9>;using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int md(int x){return (x%5+5)%5;}
int inv[]={0,1,3,2,4};
const char* gg[]={
"000000000000000000000000","000000000000000000000000","000000120120001000100001","000000000000000000000000",
"000010230130002000102302","000000000000000000000000","001020240130003020102202","002030440440334033404432",
"000000000000000000000000","001010140120113011201112","002030340240114031203311","000000000000000000000000",
"000000030110002000100001","000000030110001000000000","001020340340211032003100","000000000000000000000000",
"000000230130003000100001","000000030110002000000000","001010140220100010001000","000000000000000000000000",
"000020240130003000103300","000030240130001000003000","000000030110000000000000","001020220210100010000000"};
int aa[]={1,1,2,1,3,1,4,5,1,5,8,1,6,11,12,1,7,11,15,1,8,13,16,17};
int pr[]={1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,3,3,1,2,3,4,4};
int ty[9][9],im[432][512],addm[32][32],cost[9][9][4],pw3[10],lgmask[32],negdiv[5][32];
struct D{int v=4,lo=4,off=4;bool z=true;U fam=0;array<int,5>w{};};
struct R{array<int,5>h;array<D,9>d;};
struct Gr{vector<R>o;array<D,9>d;};
vector<Gr> Gp[9];
struct LB{D d;bool ok=false;};
LB lb[9][9][4][9];
struct Pat{array<unsigned char,9>j{};int c0,c1,big,proj,form,lam,nn;long long cost;};
int k;A ms{},pos{},anchor{},ord{},sel{},which{},v0{},v1{};
vector<Pat> all;vector<int> Uni,Anc,valid;
int t0[81],t1[243];
void gen(int i,int rem,int base,int proj,A &j,A&t){
 if(i<k){
  int tail=0;for(int z=i+1;z<k;z++)tail+=ms[z];
  for(int z=max(0,rem-tail);z<=min(ms[i],rem);z++){j[i]=z;int a=t[i]=ty[ms[i]][z];
   gen(i+1,rem-z,base+aa[a]-1,proj+pr[a]-1,j,t);}return;
 }
 if(rem)return;
 for(int g=4,used=0;g>=1&&base<24;g--)for(int a=0;a<k;a++)if(!(used>>a&1))
  for(int b=a+1;b<k;b++)if(!(used>>b&1)&&gg[t[a]][t[b]]-'0'==g){used|=(1<<a)|(1<<b);base+=g;break;}
 Pat p{};p.big=base>=24;p.proj=proj;
 for(int a=0;a<k;a++){
  p.j[a]=j[a];(a<4?p.c0:p.c1)+=(j[a]%3)*pw3[a<4?a:a-4];
  if(j[a]%5){if(!p.lam)p.lam=j[a]%5;p.nn++;}
 }
 if(p.lam)for(int a=k-1;a>=0;a--)p.form=5*p.form+(j[a]*inv[p.lam])%5;
 int id=all.size();
 if(p.big&&proj>=4)Uni.push_back(id);
 else if(p.big){
  long long d[4]={1};
  for(int a=0;a<k;a++){
   long long e[4]={};for(int u=0;u<4;u++)for(int v=0;u+v<4;v++)e[u+v]+=d[u]*cost[ms[a]][j[a]][v];
   copy(e,e+4,d);
  }
  p.cost=accumulate(d,d+4,0LL);Anc.push_back(id);
 }
 all.push_back(p);
}
void tab(int *out,int start,int n){
 out[0]=0;
 for(int i=0;i<n;i++)for(int s=0;s<pw3[i];s++)for(int u=1;u<=2;u++){
  int x=out[s]%3+u*(pos[start+i]%3),y=out[s]/3+u*(pos[start+i]/3);
  out[s+u*pw3[i]]=(x%3)+3*(y%3);
 }
}
bool allowed(const Pat&p){return t0[p.c0]==t1[p.c1];}
long long N,exh,openP,nodes,grp,orient,solves,leftTuples;int displayed;
auto start=chrono::steady_clock::now();bool stop=false;
unordered_map<uint64_t,U> fcache;
U addfam(U a,U b){
 if(a==(1u<<1))return b;if(b==(1u<<1))return a;
 if(!a||!b)abort();
 if(a>b)swap(a,b);
 uint64_t key=((uint64_t)a<<32)|b;auto t=fcache.find(key);if(t!=fcache.end())return t->second;
 U r=0;for(U x=a;x;x&=x-1)for(U y=b;y;y&=y-1)r|=1u<<addm[__builtin_ctz(x)][__builtin_ctz(y)];
 fcache.emplace(key,r);return r;
}
int meet(U f){int a=31;for(;f;f&=f-1)a&=__builtin_ctz(f);return a;}
struct Eq{A v{};int mask;};
int rot(int w,int a){return ((w<<a)|(w>>(5-a)))&31;}
bool solve(vector<Eq>E){
 if(E.empty())return true;
 // Change to coordinates given by independent, small-domain forms, then
 // check each dependent form as soon as its last coordinate is assigned.
 sort(E.begin(),E.end(),[](auto&a,auto&b){return pc(a.mask)<pc(b.mask);});
 A basis[9]{},repr[9]{};int rank=0;
 vector<vector<Eq>> L(k);
 for(auto&e:E){
  A v=e.v,c{};
  for(int i=0;i<k;i++)if(v[i]){
   int a=v[i];
   if(!basis[i][i]){
    int h=inv[a];for(int l=0;l<k;l++)basis[i][l]=v[l]*h%5;
    for(int l=0;l<rank;l++)repr[i][l]=md(-c[l]*h);
    repr[i][rank]=h;c={};c[rank++]=1;break;
   }
   for(int l=i;l<k;l++)v[l]=md(v[l]-a*basis[i][l]);
   for(int l=0;l<rank;l++)c[l]=(c[l]+a*repr[i][l])%5;
  }
  int i=rank-1;while(i>=0&&!c[i])i--;
  if(i<0){if(!(e.mask&1))return false;continue;}
  int h=inv[c[i]],w=0;for(int l=0;l<=i;l++)c[l]=c[l]*h%5;
  for(int z=0;z<5;z++)if(e.mask>>z&1)w|=1<<(z*h%5);
  L[i].push_back({c,w});
 }
 A x{};
 auto dfs=[&](auto&&self,int i)->bool{
  if(i==rank)return true;
  int w=31;for(auto&e:L[i]){int s=0;for(int l=0;l<i;l++)s+=e.v[l]*x[l];w&=rot(e.mask,md(-s));if(!w)return false;}
  for(;w;w&=w-1){x[i]=__builtin_ctz((unsigned)w);if(self(self,i+1))return true;}return false;
 };
 return dfs(dfs,0);
}
D const& entry(int i,int j){
 auto&g=Gp[ms[i]][sel[i]];
 return which[i]<0?g.d[j]:g.o[which[i]].d[j];
}
int stamp=0;vector<int>tags(1953125),domains(1953125),usedforms;
bool scalar(bool exact){
 ++stamp;usedforms.clear();
 for(int id:valid){
  auto&p=all[id];int lo=0,off=0,v=0;bool zz=true;
  for(int i=0;i<k;i++){auto&d=entry(i,p.j[i]);lo+=d.lo;off+=d.off;v+=d.v;zz&=d.z;}
  if(zz)return false;
  int mask=0;
  if(lo>=4||(p.big&&off>=4)){
   if(v>=4)return false;
   U f=1u<<1;for(int i=0;i<k;i++)f=addfam(f,entry(i,p.j[i]).fam);
   mask=meet(f);
  }else if(exact){
   int a[5]={0,-1,-1,-1,-1};
   for(int i=0;i<k;i++){
    int b[5]={-1,-1,-1,-1,-1};auto&w=entry(i,p.j[i]).w;
    for(int s=0;s<5;s++)if(a[s]>=0)for(int y=0;y<5;y++)if(w[y]>=0)
     b[(s+y)%5]=max(b[(s+y)%5],a[s]+w[y]);
    copy(b,b+5,a);
   }
   for(int s=0;s<5;s++)if(a[s]>=4)mask|=1<<s;
  }
  if(!mask)continue;
  if(mask==31)return false;
  if(!p.lam){if(mask&1)return false;continue;}
  int f=p.form;
  if(tags[f]!=stamp){tags[f]=stamp;domains[f]=31;usedforms.push_back(f);}
  domains[f]&=31^negdiv[p.lam][mask];if(!domains[f])return false;
 }
 vector<Eq>E;
 for(int f:usedforms){Eq e;e.mask=domains[f];for(int i=0;i<k;i++){e.v[i]=f%5;f/=5;}E.push_back(e);}
 solves++;return solve(E);
}
void refine(bool fixed){
 int i=-1;
 for(int z=0;z<k;z++)if(which[z]<0&&(i<0||Gp[ms[z]][sel[z]].o.size()<Gp[ms[i]][sel[i]].o.size()))i=z;
 if(i<0)orient++;
 if(!scalar(i<0))return;
 if(i<0){leftTuples++;
  if(displayed++<5){cout<<"open histogram, not a witness: ";
   for(int a=0;a<k;a++){cout<<pos[a]<<":";for(int x:Gp[ms[a]][sel[a]].o[which[a]].h)cout<<x;cout<<" ";}cout<<endl;}
  return;
 }
 int n=Gp[ms[i]][sel[i]].o.size();
 for(int s=0;s<(fixed?n:1);s++){which[i]=s;refine(true);}which[i]=-1;
}
void visit(int depth,int budget){
 nodes++;
 for(int f=depth;f<k;f++){int i=ord[f];if(!lb[ms[i]][anchor[i]][budget][0].ok)return;}
 for(int id:valid){
  auto&p=all[id];int v=0,l=0,o=0;bool z=true;
  for(int i=0;i<k;i++){
   auto&d=sel[i]<0?lb[ms[i]][anchor[i]][budget][p.j[i]].d:Gp[ms[i]][sel[i]].d[p.j[i]];
   v+=d.v;l+=d.lo;o+=d.off;z&=d.z;
  }
  if(z||(v>=4&&(l>=4||(p.big&&o>=4))))return;
 }
 if(depth==k){
  grp++;
  for(int i=0;i<k;i++)which[i]=Gp[ms[i]][sel[i]].o.size()==1?0:-1;
  bool fixed=false;
  // A one-orientation class is invariant up to translation under scaling.
  refine(fixed);return;
 }
 int i=ord[depth],m=ms[i];
 for(int s=0;s<(int)Gp[m].size();s++){int c=Gp[m][s].d[anchor[i]].v;
  if(c<=budget){sel[i]=s;visit(depth+1,budget-c);}
 }sel[i]=-1;
}
void profile(){
 tab(t0,0,4);tab(t1,4,k-4);
 for(int i=0;i<pw3[k-4];i++){int x=t1[i]%3,y=t1[i]/3;t1[i]=(3-x)%3+3*((3-y)%3);}
 for(int id:Uni)if(allowed(all[id]))return;
 int an=-1;for(int id:Anc)if(allowed(all[id])){an=id;break;}
 if(an<0)abort();
 valid.clear();for(int id=0;id<(int)all.size();id++)if(allowed(all[id]))valid.push_back(id);
 sort(valid.begin(),valid.end(),[](int a,int b){
  auto&p=all[a];auto&q=all[b];return make_pair(!p.big,p.nn)<make_pair(!q.big,q.nn);
 });
 for(int i=0;i<k;i++){anchor[i]=all[an].j[i];ord[i]=i;sel[i]=-1;}
 sort(ord.begin(),ord.begin()+k,[](int a,int b){
  auto score=[](int i){int m=ms[i],j=anchor[i];return 10000*(int)Gp[m].size()/(1+cost[m][j][0]+cost[m][j][1]);};
  return score(a)>score(b);
 });
 auto old=leftTuples;visit(0,3);N++;if(old==leftTuples)exh++;else openP++;
 if(N%250==0)cout<<"progress k="<<k<<" profiles="<<N<<" open="<<openP<<" group leaves="<<grp
 <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)stop=true;
}
void place(int i,int used,const vector<int>&H){
 if(stop)return;
 if(i==k){profile();return;}
 int z=i+1;while(z<k&&ms[z]==ms[i])z++;
 int avail=511^used;
 for(int u=avail;u;u=(u-1)&avail){
  if(pc(u)!=z-i)continue;
  bool keep=true;for(int h:H)if(im[h][u]<u){keep=false;break;}if(!keep)continue;
  int p=i;for(int a=0;a<9;a++)if(u>>a&1)pos[p++]=a;
  vector<int>sub;for(int h:H)if(im[h][u]==u)sub.push_back(h);place(z,used|u,sub);
 }
}
void sizes(int i,int rem,int upper,const vector<int>&G){
 if(stop)return;
 if(i==k){if(rem)return;all.clear();Uni.clear();Anc.clear();A j{},t{};gen(0,15,0,0,j,t);
  sort(Anc.begin(),Anc.end(),[](int a,int b){return all[a].cost<all[b].cost;});
  place(0,0,G);return;}
 for(int m=(rem+k-i-1)/(k-i);m<=min(upper,rem-(k-i-1));m++){
  ms[i]=m;sizes(i+1,rem-m,m,G);
 }
}
int main(){
 int m,n,t=0;
 for(m=1;m<=8;m++)for(int j=0;j<=m/2;j++)ty[m][j]=ty[m][m-j]=t++;
 while(cin>>m>>n){Gr g;
  for(int s=0;s<n;s++){
   R r;for(auto&h:r.h)cin>>h;
   for(int j=0;j<=m;j++){
    auto&d=r.d[j];int mask=0,hi=0;
    for(int b=0;b<5;b++){int v;cin>>v;d.w[b]=v;if(v>=0){mask|=1<<b;d.lo=min(d.lo,v);hi=max(hi,v);}}
    d.fam=1u<<mask;d.v=pc(mask)-1;d.off=max(hi,pr[ty[m][j]]-1);
    d.z=j==0||(j==5&&find(r.h.begin(),r.h.end(),5)!=r.h.end());
    auto&q=g.d[j];q.v=min(q.v,d.v);q.lo=min(q.lo,d.lo);q.off=min(q.off,d.off);q.z&=d.z;q.fam|=d.fam;
   }g.o.push_back(r);
  }Gp[m].push_back(g);
 }
 for(int m=1;m<=8;m++)for(auto&g:Gp[m])for(int j=0;j<=m;j++){
  int c=g.d[j].v;if(c>=4)continue;cost[m][j][c]++;
  for(int b=c;b<4;b++)for(int u=0;u<=m;u++){
   auto&t=lb[m][j][b][u];t.ok=true;auto&x=t.d;auto&d=g.d[u];
   x.v=min(x.v,d.v);x.lo=min(x.lo,d.lo);x.off=min(x.off,d.off);x.z&=d.z;
  }
 }
 for(int a=0;a<32;a++)for(int b=0;b<32;b++)for(int x=0;x<5;x++)if(a>>x&1)addm[a][b]|=rot(b,x);
 for(int a=1;a<5;a++)for(int w=0;w<32;w++)for(int y=0;y<5;y++)if(w>>y&1)negdiv[a][w]|=1<<md(-y*inv[a]);
 pw3[0]=1;for(int i=1;i<=9;i++)pw3[i]=pw3[i-1]*3;
 int g=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
 if((a*d-b*c)%3)for(int u=0;u<3;u++)for(int v=0;v<3;v++){
  for(int w=1;w<512;w++){int s=__builtin_ctz((unsigned)w),x=s%3,y=s/3;
   im[g][w]=im[g][w&(w-1)]|(1<<((a*x+b*y+u)%3+3*((c*x+d*y+v)%3)));}g++;
 }
 vector<int>G(g);iota(G.begin(),G.end(),0);
 for(k=7;k<=9&&!stop;k++){
  N=exh=openP=nodes=grp=orient=solves=leftTuples=0;displayed=0;sizes(0,29,8,G);
  cout<<"k="<<k<<" stop="<<stop<<" residual processed/exhausted/open "<<N<<"/"<<exh<<"/"<<openP
  <<" nodes/groups/oriented/linear-solves "<<nodes<<"/"<<grp<<"/"<<orient<<"/"<<solves
  <<" unexcluded histogram tuples "<<leftTuples<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    s=Path(td)/"test.cpp";s.write_text(src);exe=str(s.with_suffix(""))
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(s),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(rows),text=True,timeout=270,check=True)
```
