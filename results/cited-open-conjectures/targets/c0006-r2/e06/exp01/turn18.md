```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from itertools import combinations
import hashlib, shutil, subprocess

# Fix the replay discrepancy: when a row's blue cap is tight, its unknown
# edges are made red. If it now has 14 red edges, those same edges are no
# longer unknown. Turn 17 used the stale unknown mask for the second rule.
# Independently regenerate the committed trees, then try the same verifier
# on the branches previously settled by SAT, without reusing their CNFs.
work = Path(mkdtemp(prefix="mc4-ap8-replay-fixed-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using M=uint32_t;
using Rows=array<M,25>;
struct G { Rows B{},R{}; };
M bit(int i){return M(1)<<i;}
M low(int n){return bit(n)-1;}
M arc(int i,int j){return low(j)^low(i+1);}
int first(M s){return __builtin_ctz(s);}
int last(M s){return 31-__builtin_clz(s);}
int pop(M s){return __builtin_popcount(s);}
void link(Rows&r,int i,int j){r[i]|=bit(j);r[j]|=bit(i);}
const M ALL=low(25);
int p;

Rows blockers(const Rows&B,int n){
 Rows upper{},next{},hit{},pre{};
 array<Rows,8> suf{};
 for(int i=0;i<n;i++)upper[i]=low(n)^low(i+1);
 suf[7]=upper;
 for(int t=6;t>0;--t){
  M acc=0;
  for(int i=n-1;i>=0;--i){
   M s=B[i]&suf[t+1][i];
   if(t&1){suf[t][i]=acc&upper[i];acc|=s;}
   else suf[t][i]=s?(upper[i]&~low(first(s)+1)):0;
  }
 }
 pre=upper;
 for(int t=1;t<=7;t++){
  M acc=0;
  for(int i=0;i<n;i++){
   hit[i]|=pre[i]&suf[t][i];
   M s=B[i]&pre[i];
   if(t&1){next[i]=acc&upper[i];acc|=s;}
   else next[i]=s?(upper[i]&low(last(s))):0;
  }
  pre=next;
 }
 for(int i=0;i<n;i++)
  for(M s=hit[i]&upper[i];s;s&=s-1)hit[first(s)]|=bit(i);
 return hit;
}
void audit(){
 mt19937 gen(179);
 for(int n=8;n<=16;n++)for(int rep=0;rep<12;rep++){
  Rows b{},want{};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   if(int(gen()%11)<rep)link(b,i,j);
  for(M s=0;s<bit(n);s++)if(pop(s)==8){
   int v[8],k=0,miss=0,pos=-1;
   for(M q=s;q;q&=q-1)v[k++]=first(q);
   const int ord[]={0,7,1,6,2,5,3,4};
   for(int t=0;t<7;t++)if(!(b[v[ord[t]]]&bit(v[ord[t+1]]))){miss++;pos=t;}
   if(miss<=1)for(int t=0;t<7;t++)if(!miss||pos==t)link(want,v[ord[t]],v[ord[t+1]]);
  }
  if(want!=blockers(b,n))abort();
 }
}
int holes(const Rows&r){
 Rows a{};
 for(int i=0;i<25;i++)a[i]=ALL&~(r[i]|bit(i));
 int h=0,lo=0,hi=24;
 for(int k=0;k<6;k++){
  if(!(k&1)){
   for(int j=lo+1;j<=hi;j++){
    M z=a[j]&(low(j)^low(lo));
    if(!z)h++;else{int i=first(z);a[j]&=~bit(i);a[i]&=~bit(j);}
   }
   lo++;
  }else{
   for(int i=lo;i<hi;i++){
    M z=a[i]&(low(hi+1)^low(i+1));
    if(!z)h++;else{int j=last(z);a[i]&=~bit(j);a[j]&=~bit(i);}
   }
   hi--;
  }
 }
 return h;
}
bool close(G&g,int n){
 const M all=low(n);
 for(;;){
  G old=g;Rows force{};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   M in=arc(i,j),out=all&~(in|bit(i)|bit(j)),c=g.R[i]&g.R[j];
   if((c&in)&&(c&out))return false;
   M ban=(c&in)?out:(c&out)?in:0;
   force[i]|=ban&g.R[j];force[j]|=ban&g.R[i];
  }
  for(int i=0;i<n;i++)for(M z=force[i];z;z&=z-1)link(g.B,i,first(z));
  Rows hit=blockers(g.B,n);
  int d[25]{},spent=0;
  for(int i=0;i<n;i++){
   g.R[i]|=hit[i];
   if((g.R[i]&g.B[i])||pop(g.R[i])>14)return false;
   d[i]=max(0,pop(g.B[i])-10);spent+=d[i];
  }
  if(spent>8)return false;
  if(n==25){
   Rows possible{};
   for(int i=0;i<n;i++)possible[i]=all&~(bit(i)|g.R[i]);
   hit=blockers(possible,n);
   for(int i=0;i<n;i++){
    M exempt=i==24?low(p):i<p?bit(24):0;
    g.B[i]|=all&~(exempt|hit[i]|bit(i));
   }
   int left=8-2*holes(g.R)-spent;
   if(left<0)return false;
   for(int i=0;i<n;i++){
    int mx=10+d[i]+left;
    if((g.R[i]&g.B[i])||pop(g.B[i])>mx)return false;
    auto unknown=[&](){return all&~(bit(i)|g.B[i]|g.R[i]);};
    if(pop(g.B[i])==mx)for(M z=unknown();z;z&=z-1)link(g.R,i,first(z));
    if(pop(g.R[i])==14)for(M z=unknown();z;z&=z-1)link(g.B,i,first(z));
   }
  }
  if(g.R==old.R&&g.B==old.B)return true;
 }
}
struct Star{G forced;};
array<vector<Star>,25> stars;
G base;
bool eligible(int i){return i<19&&i!=p&&(i>p||p>=6);}
struct Ext{bool ok=false;M blue=0,red=0;};

void setup(){
 Rows complete{};
 for(int i=0;i<25;i++)complete[i]=ALL^bit(i);
 Rows usable=blockers(complete,25);
 for(int i=0;i<25;i++)for(int j=i+1;j<25;j++)
  if(!(usable[i]&bit(j))&&!(j==24&&i<p))link(base.B,i,j);
 if(p<24)link(base.B,p,24);
 for(int i=0;i<p;i++){
  link(base.R,i,24);
  if(p<6)link(base.B,i,p);
 }
}
void generate(){
 for(int h=0;h<=13;h++)for(M w=0;w<bit(14);w++){
  if(pop(w)!=7)continue;
  const M same=(w&bit(13))?w:low(14)^w;
  int anchor=first(same)+(first(same)>=h);
  if(anchor>p)continue;
  G s;
  for(int a=0;a<15;a++)for(int b=a+1;b<15;b++){
   if(a==h||b==h){link(s.R,a,b);continue;}
   int i=a-(a>h),j=b-(b>h);
   if(a<h&&h<b)swap(i,j);
   if(!(w&bit(i))||(w&bit(j)))link(s.B,a,b);
  }
  if(!close(s,15))continue;
  Ext ext[15][2];
  for(int gap=0;gap<15;gap++)for(int side=0;side<2;side++){
   auto up=[gap](int i){return i+(i>=gap);};
   G g;
   for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
    if(s.B[i]&bit(j))link(g.B,up(i),up(j));
    if(s.R[i]&bit(j))link(g.R,up(i),up(j));
   }
   link(g.B,up(h),gap);
   M inside=arc(min(up(h),gap),max(up(h),gap));
   for(int i=0;i<15;i++)if(i!=h&&bool(inside&bit(up(i)))!=bool(side))link(g.B,up(i),gap);
   auto&e=ext[gap][side];
   if(!(e.ok=close(g,16)))continue;
   for(int i=0;i<15;i++){
    if(g.R[gap]&bit(up(i)))e.red|=bit(i);
    if(g.B[gap]&bit(up(i)))e.blue|=bit(i);
   }
  }
  array<int,15> label{};
  auto place=[&](auto&& self,int t,int lo)->void{
   if(t<15){
    int a=lo,b=25-(15-t);
    if(t==anchor){a=max(a,p);b=min(b,p);}
    if(t==14)a=max(a,24);
    if(!ext[t][0].ok&&!ext[t][1].ok)b=min(b,lo);
    for(int j=a;j<=b;j++){
     if(t!=anchor&&j==p)continue;
     if(t<anchor&&j>=p)continue;
     if(t<h&&j>=19)continue;
     if(t==h){
      if(!eligible(j)||(base.B[j]&(bit(24)|bit(p))))continue;
      bool bad=false;for(int u=0;u<t;u++)bad|=bool(base.B[j]&bit(label[u]));
      if(bad)continue;
     }
     if(t>h&&(base.B[label[h]]&bit(j)))continue;
     label[t]=j;self(self,t+1,j+1);
    }
    return;
   }
   auto lift=[&](M z){M r=0;for(;z;z&=z-1)r|=bit(label[first(z)]);return r;};
   G g=base;
   for(int i=0;i<15;i++){g.R[label[i]]|=lift(s.R[i]);g.B[label[i]]|=lift(s.B[i]);}
   for(int i=0;i<15;i++)for(int x=i?label[i-1]+1:0;x<label[i];x++){
    bool allowed=false;M red=ALL,blue=ALL;
    for(const auto&e:ext[i])if(e.ok){
     M r=lift(e.red),b=lift(e.blue);
     if((r&g.B[x])||(b&g.R[x]))continue;
     allowed=true;red&=r;blue&=b;
    }
    if(!allowed)return;
    for(M a=red;a;a&=a-1)link(g.R,x,first(a));
    for(M a=blue;a;a&=a-1)link(g.B,x,first(a));
   }
   if(!close(g,25))return;
   int possible=0;
   for(int i=0;i<19;i++)if(eligible(i))
    possible+=pop(g.B[i])<=10&&!(g.B[i]&(bit(24)|bit(p)));
   if(possible<6+2*holes(g.R))return;
   stars[label[h]].push_back({g});
  };
  place(place,0,0);
 }
}
using Lists=array<vector<int>,25>;
bool fits(const G&a,const G&b){
 for(int i=0;i<25;i++)if((a.B[i]&b.R[i])||(a.R[i]&b.B[i]))return false;
 return true;
}
bool bill(const G&g,M possible,int h){
 int need=0,free=0,unknown=0;
 for(int i=0;i<24;i++){
  int floor=max(0,pop(g.B[i])-10);
  if(g.R[24]&bit(i)){if(!(possible&bit(i)))floor=max(1,floor);}
  else if(!(g.B[24]&bit(i))){unknown++;if(floor||(possible&bit(i)))free++;}
  need+=floor;
 }
 int fixed=pop(g.R[24]);
 for(int extra=0;extra<=unknown&&fixed+extra<=14;extra++)
  if(2*h+14-fixed-extra+need+max(0,extra-free)<=8)return true;
 return false;
}
FILE*out;
long long visits=0,closed=0,bills=0,splits=0,edges=0;
void emit(int32_t v){if(fwrite(&v,4,1,out)!=1)abort();}
bool replay(G g,const Lists &input,M chosen,M absent){
 visits++;
 if(!close(g,25)){closed++;emit(-1);return false;}
 Lists children;M possible=chosen;int pivot=-1,best=1000000000;
 for(int i=0;i<19;i++){
  if(!eligible(i)||((chosen|absent)&bit(i)))continue;
  if(pop(g.B[i])>10||(g.B[i]&(bit(24)|bit(p))))continue;
  for(int k:input[i])if(fits(g,stars[i][k].forced))children[i].push_back(k);
  if(children[i].empty())continue;
  possible|=bit(i);
  int score=children[i].size()+((g.R[24]&bit(i))?0:100000);
  if(score<best){best=score;pivot=i;}
 }
 if(!bill(g,possible,holes(g.R))){bills++;emit(-2);return false;}
 if(pivot>=0){
  splits++;emit(100+pivot);emit(children[pivot].size());
  if(replay(g,children,chosen,absent|bit(pivot)))return true;
  for(int k:children[pivot]){
   emit(k);G u=g;const G&f=stars[pivot][k].forced;
   for(int i=0;i<25;i++){u.R[i]|=f.R[i];u.B[i]|=f.B[i];}
   if(replay(u,children,chosen|bit(pivot),absent))return true;
  }
  return false;
 }
 int m=26,a=-1,b=-1;
 for(int i=0;i<25;i++){
  M q=ALL&~(g.R[i]|g.B[i]|bit(i));
  if(q&&pop(q)<m){m=pop(q);a=i;b=first(q);}
 }
 if(a<0){
  emit(-3);printf("MASKS");for(int i=0;i<25;i++)printf(" %x",g.R[i]>>(i+1));puts("");
  return true;
 }
 edges++;emit(1000+25*a+b);
 G u=g;link(u.B,a,b);if(replay(u,children,chosen,absent))return true;
 link(g.R,a,b);return replay(g,children,chosen,absent);
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;if(p==1)audit();
 setup();
 // Degrees alone rule out p>=16 (including p=25, the all-red case).
 // Otherwise generate stars unless root propagation already contradicts.
 G root=base;
 if(close(root,25))generate();
 Lists initial;int total=0;
 for(int v=0;v<25;v++)for(size_t k=0;k<stars[v].size();k++){initial[v].push_back(k);total++;}
 out=fopen(argv[2],"wb");if(!out)return 2;
 bool found=replay(base,initial,0,0);fclose(out);
 printf("p=%d found=%d stars=%d nodes=%lld closure=%lld degree=%lld star-splits=%lld edge-splits=%lld\n",
        p+1,found,total,visits,closed,bills,splits,edges);
}
'''
(work/"replay.cc").write_text(src)
exe=work/"replay"
subprocess.run([shutil.which("c++") or "g++","-O3","-march=native","-std=c++17",
                str(work/"replay.cc"),"-o",str(exe)],check=True)
expected={2:"7e91fcd701afed5dd059455024d33a0d800f5c797d9baf184804dadbfe526624",
          1:"7e5c6d1430b97acfed32cc18e564bf86dba5df5367ac8635a03e5da44b340451"}
print("Artifacts",work,"verifier SHA256",hashlib.sha256(src.encode()).hexdigest(),flush=True)
start=monotonic()
manifest=[]
for p in (1,2,*range(3,26)):
    left=270-(monotonic()-start)
    if left<2:break
    path=work/f"p{p}.tree"
    try:
        proc=subprocess.run([str(exe),str(p),str(path)],check=True,capture_output=True,
                            timeout=min(left,65 if p<=2 else 32))
    except subprocess.TimeoutExpired:
        print("p",p,"additional replay timed out; no conclusion from this run",flush=True)
        continue
    text=proc.stdout.decode().strip()
    print(text,flush=True)
    if "MASKS" in text:
        row=next(x for x in text.splitlines() if x.startswith("MASKS"))
        masks=[int(x,16) for x in row.split()[1:]]
        assert len(masks)==25
        def red(i,j):
            a,b=sorted((i,j))
            return masks[a]>>(b-a-1)&1
        four=eight=nr=nb=0
        for a,b,c,d in combinations(range(25),4):
            four+=1;nr+=red(a,b)&red(b,c)&red(c,d)&red(d,a)
        for a,b,c,d,e,f,g,h in combinations(range(25),8):
            eight+=1;nb+=not(red(a,h)|red(h,b)|red(b,g)|red(g,c)|red(c,f)|red(f,d)|red(d,e))
        print("n4,red,n8,blue",four,nr,eight,nb,flush=True)
        assert (four,nr,eight,nb)==(12650,0,1081575,0)
        break
    with path.open("rb") as f:digest=hashlib.file_digest(f,"sha256").hexdigest()
    manifest.append(f"{p} {path.stat().st_size} {digest}")
    print("tree",manifest[-1],("MATCH" if digest==expected.get(p) else "") ,flush=True)
    if p in expected:assert digest==expected[p], "original tree still not reproduced"
(work/"manifest.txt").write_text("\n".join(manifest)+"\n")
print("retained",len(manifest),"branch trees; manifest SHA256",
      hashlib.sha256((work/"manifest.txt").read_bytes()).hexdigest(),flush=True)
```
