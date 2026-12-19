```python
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
import numpy as np

seeds = [
    ("013123",3,32,2), ("013123",2,33,4), ("013123",0,37,15),
    ("014034124234",15,0,3), ("014034124234",8,0,16), ("014034124234",0,0,12),
    ("015034045125234245",63,0,3), ("015034045125234245",32,0,44),
    ("015034045125234245",0,0,22), ("014035045124236246356456",255,0,3),
    ("014035045124236246356456",246,0,7), ("015034046056125234246256",0,0,22),
    ("014037045057124236245256367567",938,0,7),
    ("014034127145156167238278345356368678",3300,0,8),
]
D = [tuple((a+s*i)%4 for i in range(4)) for a in range(4) for s in (1,-1)]
H = [h for h in range(256)
     if all((h>>(2*i)&3)<=1+max([-1]+[h>>(2*j)&3 for j in range(i)]) for i in range(4))]
assert len(H)==15
sat = np.array([15 if m.bit_count()>=3 else m for m in range(16)],dtype=np.uint32)

def seed_profile(digits,mark):
    F=[tuple(map(int,digits[k:k+3])) for k in range(0,len(digits),3)]
    n=1+max(map(max,F))
    adj=[set() for _ in range(n)]
    marked=[f for j,f in enumerate(F) if mark>>j&1]
    touched=set().union(*marked)
    for f in F:
        for i in f: adj[i].update(set(f)-{i})
    meta=sum(1<<i for i in range(4) if len(adj[i])==2 and i not in touched)
    meta|=16*(2 in adj[0])+32*(3 in adj[1])
    interior=np.arange(4**(n-4),dtype=np.uint32)<<8
    out=[]
    for h in H:
        code=interior|h
        c=[(code>>(2*i))&3 for i in range(n)]
        bit=[1<<x for x in c]
        keep=np.ones(len(code),dtype=bool)
        for a,b,t in marked: keep&=(c[a]!=c[b])&(c[b]!=c[t])&(c[t]!=c[a])
        masks=np.zeros(len(code),dtype=np.uint32)
        for i in range(n):
            seen=np.bitwise_or.reduce([bit[x] for x in adj[i]],axis=0)
            if i<4: masks|=(15 if i in touched else sat[seen])<<(4*i)
            elif i not in touched:
                need=min(len(adj[i]),3)
                lut=np.array([v.bit_count()>=need for v in range(16)])
                keep&=lut[seen]
        maximal=[]
        for m in sorted(map(int,np.unique(masks[keep])),key=int.bit_count,reverse=True):
            if not any((t&m)==m for t in maximal): maximal.append(m)
        out.append(tuple(sorted(maximal)))
    return meta,tuple(out)

def orient(p,at):
    meta,rows=p
    meta2=sum((meta>>at[i]&1)<<i for i in range(4))
    meta2+=sum((meta>>(4+at[i]%2)&1)<<(4+i) for i in range(2))
    ans=[None]*15
    for h,row in zip(H,rows):
        c=[h>>(2*j)&3 for j in at]
        order=list(dict.fromkeys(c+list(range(4))))
        g=sum(order.index(x)<<(2*i) for i,x in enumerate(c))
        lut=[sum(1<<order.index(t) for t in range(4) if m>>t&1) for m in range(16)]
        ans[H.index(g)]=tuple(sorted(sum(lut[m>>(4*j)&15]<<(4*i) for i,j in enumerate(at)) for m in row))
    return meta2,tuple(ans)

variants=[]
counts=[]
for b,(digits,mark,meta,sz) in enumerate(seeds):
    p=seed_profile(digits,mark)
    assert p[0]==meta and sum(map(len,p[1]))==sz
    assert any(all((m>>(4*i)&15).bit_count() >= 3-(meta>>i&1) for i in range(4))
               for row in p[1] for m in row)
    seen=set()
    for d,at in enumerate(D):
        q=orient(p,at)
        if q not in seen:
            seen.add(q); variants.append((b,d,q))
    counts.append(len(seen))

def key(F): return tuple(sorted(tuple(sorted(f)) for f in F))
def move(F,p): return key(tuple(p[x] for x in f) for f in F)
A=set()
for inc in combinations(range(8),4):
    for j0 in range(4):
        i,j=0,j0; seen=set(); F=[]
        for k in range(8):
            if (i,j) in seen: break
            seen.add((i,j))
            if k in inc:
                t=(i+1)%4; F.append((i,t,4+j)); i=t
            else:
                t=(j+1)%4; F.append((i,4+j,4+t)); j=t
        if len(seen)==8: A.add(key(F))
maps=[a+tuple(4+j for j in b) for a,b in product(D,repeat=2)]
rings=sorted({min(move(F,p) for p in maps) for F in A})
cases=[]
for F in rings:
    aut=[tuple(F.index(tuple(sorted(p[x] for x in f))) for f in F) for p in maps if move(F,p)==F]
    reps=[m for m in range(256) if m==min(sum(1<<a[j] for j in range(8) if m>>j&1) for a in aut)]
    cases.append((F,reps))
assert (len(A),len(cases),sum(len(r) for F,r in cases))==(124,7,1063)
print("distinct orientations by basis member:",counts,"total",len(variants),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using M=uint16_t;
using Rows=array<vector<M>,15>;
int pc(int m){return __builtin_popcount(m);}
int sat(int m){return pc(m)>=3?15:m;}
struct Profile{int id,d,meta; Rows a;};
bool contains(const Rows&out,const Rows&want){
 for(int j=0;j<15;j++)for(M t:want[j]){
  bool ok=false;for(M u:out[j])if((u&t)==t){ok=true;break;}
  if(!ok)return false;
 }return true;
}
void add(vector<M>&row,M t){
 for(M u:row)if((u&t)==t)return;
 row.erase(remove_if(row.begin(),row.end(),[t](M u){return (t&u)==u;}),row.end());
 row.push_back(t);
}
struct R{int j,rain;M outer;vector<M> good;};
int main(){
 int H[15],ix[256]={};for(int j=0;j<15;j++){cin>>H[j];ix[H[j]]=j;}
 int V;cin>>V;vector<Profile> B(V);
 for(auto&p:B){
  cin>>p.id>>p.d>>p.meta;
  for(auto&row:p.a){int k;cin>>k;row.resize(k);for(auto&t:row)cin>>t;}
 }
 // Expand a canonical inner profile into the color labels of each actual inner rim.
 vector<array<vector<M>,256>> old(V);
 for(int h=0;h<256;h++){
  int actual[4],nc=0,canon[4]={-1,-1,-1,-1},g=0;
  for(int i=0;i<4;i++){int c=h>>(2*i)&3;
   if(canon[c]<0){actual[nc]=c;canon[c]=nc++;}
   g|=canon[c]<<(2*i);
  }
  for(int c=0;c<4;c++)if(canon[c]<0){actual[nc]=c;canon[c]=nc++;}
  assert(H[ix[g]]==g);
  int lut[16]={};
  for(int m=0;m<16;m++)for(int k=0;k<4;k++)if(m>>k&1)lut[m]|=1<<actual[k];
  for(int v=0;v<V;v++)for(M t:B[v].a[ix[g]]){
   int u=0;for(int i=0;i<4;i++)u|=lut[t>>(4*i)&15]<<(4*i);
   old[v][h].push_back(u);
  }
 }
 int supers[16]={},outerflag[16]={};
 for(int s=0;s<16;s++){
  for(int u=0;u<16;u++)if((s&u)==s)supers[s]|=1<<u;
  for(int i=0;i<4;i++)if(s>>i&1)outerflag[s]|=15<<(4*i);
 }
 map<int,int> hits,bound,simul;
 int minlab=257,minpat=16,minsz=100000,zero=0,fail=0,trans=0;
 array<int,5>worst{};
 int nr;cin>>nr;
 for(int ri=0;ri<nr;ri++){
  array<array<int,3>,8> F;int adj[8]={};
  for(auto&f:F){
   for(int&x:f)cin>>x;
   for(int a:f)for(int b:f)if(a!=b)adj[a]|=1<<b;
  }
  for(int i=0;i<8;i++)assert(pc(adj[i])>=3);
  vector<R> T;
  for(int j=0;j<15;j++)for(int h=0;h<256;h++){
   int c[8],cm[4]={},seen[8]={},rain=0,outer=0,code=h|(H[j]<<8);
   for(int i=0;i<8;i++){c[i]=code>>(2*i)&3;cm[c[i]]|=1<<i;}
   for(int i=0;i<8;i++)for(int x=0;x<4;x++)if(cm[x]&adj[i])seen[i]|=1<<x;
   for(int i=0;i<4;i++)outer|=sat(seen[4+i])<<(4*i);
   for(int k=0;k<8;k++){auto [a,b,t]=F[k];if(c[a]!=c[b]&&c[b]!=c[t]&&c[t]!=c[a])rain|=1<<k;}
   R r{j,rain,(M)outer,vector<M>(V)};
   for(int v=0;v<V;v++)for(M m:old[v][h]){
    int bad=0;
    for(int i=0;i<4;i++)if(pc((m>>(4*i)&15)|seen[i])<3)bad|=1<<i;
    r.good[v]|=supers[bad];if(r.good[v]==65535)break;
   }
   T.push_back(move(r));
  }
  int nm;cin>>nm;int rf=0,rz=0;
  for(int t=0;t<nm;t++){
   int mark;cin>>mark;
   int touch=0;for(int k=0;k<8;k++)if(mark>>k&1)for(int x:F[k])touch|=1<<x;
   int inner=1<<(touch&15); M addout=outerflag[touch>>4];
   vector<Rows> out(V);
   for(auto&r:T)if((r.rain&mark)==mark){
    M m=r.outer|addout;
    for(int v=0;v<V;v++)if(r.good[v]&inner)add(out[v][r.j],m);
   }
   for(int v=0;v<V;v++){
    int hit=0,lab=0,pat=0,sz=0,nonempty=0;trans++;
    for(auto&p:B)if(!p.meta && !(hit>>p.id&1) && contains(out[v],p.a))hit|=1<<p.id;
    for(int j=0;j<15;j++){
     auto&r=out[v][j];sz+=r.size();nonempty+=!r.empty();
     if(find(r.begin(),r.end(),65535)==r.end())continue;
     int used=0;for(int i=0;i<4;i++)used|=1<<(H[j]>>(2*i)&3);
     int w=1;for(int i=0;i<pc(used);i++)w*=4-i;
     lab+=w;pat++;
    }
    hits[hit]++;bound[nonempty]++;simul[pat]++;
    minsz=min(minsz,sz);minpat=min(minpat,pat);
    if(lab<minlab){minlab=lab;worst={ri,mark,B[v].id,B[v].d,hit};}
    if(!hit){
     if(fail<12)cout<<"exception core,mark,seed,orientation,valid-boundary-count "<<ri<<" "<<mark<<" "<<B[v].id<<" "<<B[v].d<<" "<<lab<<"\n";
     fail++;rf++;
    }
    if(!lab){zero++;rz++;}
   }
  }
  cout<<"core "<<ri<<" cases "<<nm*V<<" noncontainments "<<rf<<" zero-valid "<<rz<<endl;
 }
 cout<<"transfers "<<trans<<" exceptions "<<fail<<" zero-valid "<<zero<<" min-maximal-states "<<minsz
     <<" min-valid-boundary-orbits "<<minpat<<" min-labeled-valid-boundaries "<<minlab<<" attaining";
 for(int x:worst)cout<<" "<<x;cout<<"\n";
 cout<<"simultaneously-valid orbit histogram";for(auto [k,v]:simul)cout<<" "<<k<<":"<<v;cout<<"\n";
 cout<<"deferred orbit histogram";for(auto [k,v]:bound)cout<<" "<<k<<":"<<v;cout<<"\n";
 if(!fail){
  int best=15,mask=0,nways=0,common=(1<<14)-1;
  for(auto [h,c]:hits)common&=h;
  for(int s=1;s<(1<<14);s++){
   if(pc(s)>best)continue;bool ok=true;for(auto [h,c]:hits)if(!(h&s)){ok=false;break;}
   if(ok){if(pc(s)<best){best=pc(s);mask=s;nways=0;}nways++;}
  }
  cout<<"different basis-hit masks "<<hits.size()<<" intersection "<<common<<" minimum cover size "<<best
      <<" example mask "<<mask<<" number of minimum covers "<<nways<<"\n";
 }
}
'''
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"transfer.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    "transfer.cpp","-o","transfer"],cwd=w,check=True)
    data=[*H,len(variants)]
    for b,d,(meta,rows) in variants:
        data.extend((b,d,meta))
        for row in rows: data.extend((len(row),*row))
    data.append(len(cases))
    for F,reps in cases:
        for f in F: data.extend(f)
        data.extend((len(reps),*reps))
    subprocess.run(["./transfer"],input=" ".join(map(str,data)),text=True,cwd=w,check=True,timeout=240)
```
