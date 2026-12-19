```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from time import monotonic
import hashlib, shutil, struct, subprocess

# Independently verify the *entire* 25-branch manifest from turn 18.
# This implementation uses integer longest paths for blockers, not the
# verifier's seven layers of prefix/suffix bitsets. No old files needed.
work = Path(mkdtemp(prefix="mc4-ap8-final-certificate-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using Rows=array<U,25>;
struct G {Rows r{},b{};};
int p;
U B(int i){return 1u<<i;}
U low(int k){return B(k)-1;}
const U ALL=low(25);
int pop(U q){return __builtin_popcount(q);}
int idx(U q){return __builtin_ctz(q);}
void put(Rows&a,int i,int j){a[i]|=B(j);a[j]|=B(i);}
U inside(int i,int j){return low(j)^low(i+1);}

Rows blockers(const Rows& blue,int n){
 int l[26][26]{},r[26][26]{},odd[26][26]{},even[26][26]{};
 Rows ans{};
 for(int i=0;i<n;i++)l[i][i]=r[i][i]=1;
 for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
  l[i][j]=l[i][j-1];r[i][j]=r[i+1][j];
  if(blue[i]&B(j)){
   l[i][j]=max(l[i][j],1+r[i+1][j]);
   r[i][j]=max(r[i][j],1+l[i][j-1]);
  }
 }
 for(int d=n-1;d>0;d--)for(int i=0,j=d;j<n;i++,j++){
  int a=max(1,odd[i][j+1]),b=i?even[i-1][j]:0;
  if(j+1<n&&(blue[i]&B(j+1))&&even[i][j+1])
   a=max(a,1+even[i][j+1]);
  if(i&&(blue[j]&B(i-1)))b=max(b,1+odd[i-1][j]);
  odd[i][j]=a;even[i][j]=b;
  if(min(a,7)+r[i+1][j]>=8||(b&&min(b,6)+l[i][j-1]>=8))put(ans,i,j);
 }
 return ans;
}
int holes(const Rows& red){
 Rows a;
 for(int i=0;i<25;i++)a[i]=ALL&~(B(i)|red[i]);
 int h=0,lo=0,hi=24;
 for(int pass=0;pass<6;pass++){
  Rows next{};
  if(pass%2==0){
   for(int j=lo+1;j<=hi;j++){
    U z=a[j]&(low(j)^low(lo));
    if(!z)h++;else for(z&=z-1;z;z&=z-1)put(next,j,idx(z));
   }
   lo++;
  }else{
   for(int i=lo;i<hi;i++){
    U z=a[i]&(low(hi+1)^low(i+1));
    if(!z)h++;else for(z^=B(31-__builtin_clz(z));z;z&=z-1)put(next,i,idx(z));
   }
   hi--;
  }
  a=next;
 }
 return h;
}
bool close(G&g,int n){
 U all=low(n);
 for(;;){
  G old=g;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   U I=inside(i,j),O=all&~(I|B(i)|B(j)),c=g.r[i]&g.r[j];
   if((c&I)&&(c&O))return false;
   U ban=(c&I)?O:(c&O)?I:0;
   for(U q=g.r[i]&ban;q;q&=q-1)put(g.b,j,idx(q));
   for(U q=g.r[j]&ban;q;q&=q-1)put(g.b,i,idx(q));
  }
  Rows z=blockers(g.b,n);
  int d[25]{},cost=0;
  for(int i=0;i<n;i++){
   g.r[i]|=z[i];
   if((g.r[i]&g.b[i])||pop(g.r[i])>14)return false;
   cost+=(d[i]=max(0,pop(g.b[i])-10));
  }
  if(cost>8)return false;
  if(n==25){
   Rows pos;
   for(int i=0;i<n;i++)pos[i]=ALL&~(B(i)|g.r[i]);
   z=blockers(pos,25);
   for(int i=0;i<n;i++){
    U exempt=i==24?low(p):i<p?B(24):0;
    g.b[i]|=ALL&~(B(i)|z[i]|exempt);
   }
   int cash=8-cost-2*holes(g.r);
   if(cash<0)return false;
   for(int i=0;i<n;i++){
    int mx=10+d[i]+cash;
    if((g.r[i]&g.b[i])||pop(g.b[i])>mx)return false;
    if(pop(g.b[i])==mx)
     for(U q=ALL&~(B(i)|g.b[i]);q;q&=q-1)put(g.r,i,idx(q));
    if(pop(g.r[i])==14)
     for(U q=ALL&~(B(i)|g.r[i]);q;q&=q-1)put(g.b,i,idx(q));
   }
  }
  if(g.r==old.r&&g.b==old.b)return true;
 }
}
G base;
array<vector<G>,25> stars;
bool eligible(int i){return i<19&&i!=p&&(i>p||p>=6);}
bool canown(const G&g,int i){
 return eligible(i)&&pop(g.b[i])<=10&&!(g.b[i]&(B(p)|B(24)));
}
void setup(){
 int walk[]={0,7,1,6,2,5,3,4};
 for(int i=0;i<25;i++)for(int j=i+1;j<25;j++){
  bool allowed=false;
  for(int k=0;k<7;k++){
   auto ab=minmax(walk[k],walk[k+1]);
   if(i>=ab.first&&j-i>=ab.second-ab.first&&24-j>=7-ab.second)allowed=true;
  }
  if(!allowed&&!(j==24&&i<p))put(base.b,i,j);
 }
 for(int i=0;i<p;i++){put(base.r,i,24);if(p<6)put(base.b,i,p);}
 if(p<24)put(base.b,p,24);
}
struct Ext{bool ok;U b,r;};
void generate(){
 for(int h=0;h<14;h++)for(U w=0;w<B(14);w++){
  if(pop(w)!=7)continue;
  U same=(w&B(13))?w:low(14)^w;
  int k0=idx(same),anchor=k0+(k0>=h);
  if(anchor>p)continue;
  G s;
  for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
   if(i==h||j==h){put(s.r,i,j);continue;}
   int a=i-(i>h),b=j-(j>h);if(i<h&&h<j)swap(a,b);
   if(!(w&B(a))||(w&B(b)))put(s.b,i,j);
  }
  if(!close(s,15))continue;
  Ext ext[15][2]{};
  for(int gap=0;gap<15;gap++)for(int side=0;side<2;side++){
   G temp;auto f=[&](int i){return i+(i>=gap);};
   for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
    if(s.r[i]&B(j))put(temp.r,f(i),f(j));
    if(s.b[i]&B(j))put(temp.b,f(i),f(j));
   }
   put(temp.b,f(h),gap);
   U I=inside(min(f(h),gap),max(f(h),gap));
   for(int i=0;i<15;i++)if(i!=h&&bool(I&B(f(i)))!=bool(side))put(temp.b,gap,f(i));
   Ext&e=ext[gap][side];
   if(!(e.ok=close(temp,16)))continue;
   for(int i=0;i<15;i++){
    if(temp.r[gap]&B(f(i)))e.r|=B(i);
    if(temp.b[gap]&B(f(i)))e.b|=B(i);
   }
  }
  int lab[15];
  auto place=[&](auto&&self,int t,int lo)->void{
   if(t<15){
    int a=lo,b=10+t;
    if(t==anchor){a=max(a,p);b=min(b,p);}
    if(t==14)a=max(a,24);
    if(!ext[t][0].ok&&!ext[t][1].ok)b=min(b,lo);
    for(int j=a;j<=b;j++){
     if((t!=anchor&&j==p)||(t<anchor&&j>=p)||(t<h&&j>=19))continue;
     if(t==h){
      if(!canown(base,j))continue;
      bool bad=false;for(int u=0;u<t;u++)bad|=bool(base.b[j]&B(lab[u]));
      if(bad)continue;
     }
     if(t>h&&(base.b[lab[h]]&B(j)))continue;
     lab[t]=j;self(self,t+1,j+1);
    }
    return;
   }
   G g=base;
   auto lift=[&](U x){U z=0;for(;x;x&=x-1)z|=B(lab[idx(x)]);return z;};
   for(int i=0;i<15;i++){g.r[lab[i]]|=lift(s.r[i]);g.b[lab[i]]|=lift(s.b[i]);}
   for(int t=0;t<15;t++)for(int x=t?lab[t-1]+1:0;x<lab[t];x++){
    U fr=ALL,fb=ALL;bool ok=false;
    for(const Ext&e:ext[t])if(e.ok){
     U rr=lift(e.r),bb=lift(e.b);
     if((rr&g.b[x])||(bb&g.r[x]))continue;
     ok=true;fr&=rr;fb&=bb;
    }
    if(!ok)return;
    for(U q=fr;q;q&=q-1)put(g.r,x,idx(q));
    for(U q=fb;q;q&=q-1)put(g.b,x,idx(q));
   }
   if(!close(g,25))return;
   int possible=0;for(int i=0;i<19;i++)possible+=canown(g,i);
   if(possible>=6+2*holes(g.r))stars[lab[h]].push_back(g);
  };
  place(place,0,0);
 }
}
using Dom=array<vector<int>,25>;
bool fit(const G&a,const G&b){
 for(int i=0;i<25;i++)if((a.r[i]&b.b[i])||(a.b[i]&b.r[i]))return false;
 return true;
}
bool affordable(const G&g,U can){
 int H=holes(g.r),fixed=pop(g.r[24]),maxdeg=min(14,24-pop(g.b[24]));
 for(int d=fixed;d<=maxdeg;d++){
  int cost=2*H+14-d,gratis=0;
  for(int i=0;i<24;i++){
   int need=max(0,pop(g.b[i])-10);
   if((g.r[24]&B(i))&&!(can&B(i)))need=max(1,need);
   cost+=need;
   if(!((g.r[24]|g.b[24])&B(i))&&(need||(can&B(i))))gratis++;
  }
  if(cost+max(0,d-fixed-gratis)<=8)return true;
 }
 return false;
}
FILE*out;
void token(int32_t v){if(fwrite(&v,4,1,out)!=1)abort();}
void visit(G g,const Dom&dom,U yes,U no){
 if(!close(g,25)){token(-1);return;}
 Dom choices;U can=yes;
 int v=-1,best=1000000000;
 for(int x=0;x<19;x++)if(!((yes|no)&B(x))&&canown(g,x)){
  for(int t:dom[x])if(fit(g,stars[x][t]))choices[x].push_back(t);
  if(choices[x].empty())continue;
  can|=B(x);
  int score=choices[x].size()+((g.r[24]&B(x))?0:100000);
  if(score<best){best=score;v=x;}
 }
 if(!affordable(g,can)){token(-2);return;}
 if(v>=0){
  token(100+v);token(choices[v].size());visit(g,choices,yes,no|B(v));
  for(int k:choices[v]){
   token(k);G u=g;
   for(int i=0;i<25;i++){u.r[i]|=stars[v][k].r[i];u.b[i]|=stars[v][k].b[i];}
   visit(u,choices,yes|B(v),no);
  }
  return;
 }
 int a=-1,b=-1,m=26;
 for(int i=0;i<25;i++){
  U q=ALL&~(g.b[i]|g.r[i]|B(i));
  if(q&&pop(q)<m){m=pop(q);a=i;b=idx(q);}
 }
 if(a<0){
  printf("MODEL");for(int i=0;i<25;i++)printf(" %x",g.r[i]>>(i+1));
  puts("");fflush(stdout);exit(3);
 }
 token(1000+25*a+b);
 G u=g;put(u.b,a,b);visit(u,choices,yes,no);
 put(g.r,a,b);visit(g,choices,yes,no);
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;setup();
 G test=base;
 if(close(test,25))generate();
 Dom dom;
 for(int i=0;i<25;i++)for(size_t k=0;k<stars[i].size();k++)dom[i].push_back(k);
 out=fopen(argv[2],"wb");if(!out)return 2;
 visit(base,dom,0,0);fclose(out);
}
'''
(work/"independent.cc").write_text(src)
exe=work/"independent"
subprocess.run([shutil.which("c++") or "g++","-O3","-march=native","-std=c++17",
                str(work/"independent.cc"),"-o",str(exe)],check=True)
print("Artifacts",work,"independent source SHA256",hashlib.sha256(src.encode()).hexdigest(),flush=True)

# The 24-row lower certificate, checked directly without any solver,
# orientation, saturation assumption, or interval dynamic program.
rows=[int(s,16) for s in
      "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]
def audit_colouring(rows):
    n=len(rows)
    adj=[[0]*n for _ in rows]
    for i,mask in enumerate(rows):
        assert 0<=mask<1<<(n-i-1)
        for j in range(i+1,n):
            adj[i][j]=adj[j][i]=mask>>(j-i-1)&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(range(n),4):
        n4+=1; nr+=adj[a][b]&adj[b][c]&adj[c][d]&adj[d][a]
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        n8+=1; nb+=not(adj[a][h]|adj[h][b]|adj[b][g]|adj[g][c]|adj[c][f]|adj[f][d]|adj[d][e])
    return n4,nr,n8,nb
lower=audit_colouring(rows)
assert lower==(10626,0,735471,0)
print("Lower certificate: edges red/blue",sum(x.bit_count() for x in rows),
      276-sum(x.bit_count() for x in rows),"n4/red/n8/blue",lower,flush=True)

# Independent syntax pass: neither a truncated proof nor a SAT leaf
# can contribute to the verified-node total.
def parse(data):
    ints=memoryview(data).cast("i")
    i=0
    stats=[0,0,0,0]
    def take():
        nonlocal i
        x=ints[i];i+=1
        return x
    def visit():
        v=take()
        if v==-1:stats[0]+=1
        elif v==-2:stats[1]+=1
        elif 100<=v<125:
            stats[2]+=1
            n=take();assert n>0
            visit()
            prev=-1
            for _ in range(n):
                x=take();assert x>prev;prev=x
                visit()
        else:
            assert 1000<=v<1625
            x,y=divmod(v-1000,25);assert x!=y
            stats[3]+=1;visit();visit()
    visit()
    assert i==len(ints)
    return stats

manifest=[]
totals=[0]*4
t0=monotonic()
for p in range(1,26):
    tree=work/f"p{p}.tree"
    proc=subprocess.run([str(exe),str(p),str(tree)],capture_output=True,timeout=60)
    if proc.returncode==3:
        masks=[int(x,16) for x in proc.stdout.decode().split()[1:]]
        assert len(masks)==25
        counts=audit_colouring(masks)
        print("candidate",p,*(f"{x:x}" for x in masks),"n4/red/n8/blue",counts,flush=True)
        assert counts==(12650,0,1081575,0)
        break
    proc.check_returncode()
    data=tree.read_bytes()
    stats=parse(data)
    totals=[x+y for x,y in zip(totals,stats)]
    manifest.append(f"{p} {len(data)} {hashlib.sha256(data).hexdigest()}")
    print("verified tree",p,"nodes",sum(stats),flush=True)
else:
    data=("\n".join(manifest)+"\n").encode()
    (work/"manifest.txt").write_bytes(data)
    digest=hashlib.sha256(data).hexdigest()
    print("All 25 independent trees: closure leaves, degree leaves, star splits, edge splits",
          totals,"total nodes",sum(totals),"manifest SHA256",digest,flush=True)
    assert digest=="f63bd885bee469435318b651959ef864436cdf5307a3af3166865f32898fe641"
    print("MATCH: every branch tree reproduced byte-for-byte; seconds",round(monotonic()-t0,1),flush=True)
```
