```python
import base64, itertools as it, json, shutil, subprocess, tempfile, time, zlib
from collections import Counter
from pathlib import Path
import numpy as np

payload=r"""c-p;`OOit&2t_x<K+)%CE!NxrHW~y$O}cv4gCwUw;ewDc0*nL!A|&XLArjJe1xzoDF(P>)6OySyV`glIsT(#r8`{SGedpaR2-&ye4GnwxGl+#)7Thgti!icPLk=m3u3ps?7gAh^;$zsep=c_m$vFDWh#YVRrWQVjZZefBUU9J#f0LUpxy|J^mn)bZAH&&AMYn1ZZ7V`JhK=LKo+sjV25~F2d=%PNp+yT#Ukl|yyQVDB;OT%QpOxgZGO-88WT<14ygKEG8&_xK*41En6wz?zQA~!CXK{CqxN&u!c~-aDy%YabC&BFQxlP*a>6G6Z*5kEv&C<4J6~?o_C!G(FN#*sPfd%SF5y!$GVSH#S^Pz_QVWnuFDRe!~6fsd8*)1NZ%+q%Sb?5ZV;QhDY*W&RmqRcbZy#5viXQQSGo<}e@ww~`RC$7G4L03e-h;~iowr{=QW@|T(h6e~os-P`>e*nIwU^@"""
data=json.loads(zlib.decompress(base64.b85decode(payload)))
pw=3**np.arange(5,dtype=np.int32)
V=(np.arange(243)[:,None]//pw%3).astype(np.int16)

def canonical(points,caps,d):
    # Return the canonical colored parent and every map taking it there.
    # Hyperplane signatures restrict which ordered affine frames need testing.
    U=V[points,:d]; n=len(U); b=d+1; N=3**d
    allv=V[:N,:d]
    dirs=allv[1:]; dirs=dirs[dirs[np.arange(N-1),(dirs!=0).argmax(1)]==1]
    slab=dirs@U.T%3
    weight=13**np.array(caps)
    profile=np.stack([(slab==i)@weight for i in range(3)],axis=1)
    sigs=[(caps[i],tuple(sorted(profile[np.arange(len(slab)),slab[:,i]])))
          for i in range(n)]
    order={s:j for j,s in enumerate(sorted(set(sigs)))}
    sig=np.array([order[s] for s in sigs])
    H=np.column_stack(((1-U.sum(1))%3,U)).astype(np.int16)
    B=np.array(list(it.combinations(range(n),b)))
    J=np.arange(len(B))
    M=np.concatenate([H[B].transpose(0,2,1),np.broadcast_to(np.eye(b,dtype=np.int16),(len(B),b,b))],axis=2)
    ok=np.ones(len(B),dtype=bool)
    for k in range(b):
        piv=k+(M[:,k:,k]!=0).argmax(1)
        ok&=M[J,piv,k]!=0
        tmp=M[J,piv].copy(); M[J,piv]=M[:,k]; M[:,k]=tmp
        M[:,k]=M[:,k]*M[:,k,k,None]%3
        f=M[:,:,k].copy(); f[:,k]=0
        M=(M-f[:,:,None]*M[:,None,k,:])%3
    assert ok.any()
    key=np.sort(sig[B],axis=1)@(16**np.arange(b-1,-1,-1,dtype=np.int64))
    idx=np.flatnonzero(ok&(key==key[ok].min()))
    perm=np.array(list(it.permutations(range(b))))
    hfull=np.column_stack(((1-allv.sum(1))%3,allv)).astype(np.int16)
    best=None; tabs=[]
    for j in idx:
        s=sig[B[j]]
        pp=perm[(s[perm]==np.sort(s)).all(1)]
        inv=M[j,:,b:]
        maps=((hfull@inv.T%3)[:,pp[:,1:]].transpose(1,0,2)@pw[:d]).astype(np.int16)
        rows=np.sort(maps[:,points]+256*(2-np.array(caps)),axis=1)
        k=np.lexsort(rows[:,::-1].T)[0]
        rep=tuple(map(int,rows[k]))
        if best is None or rep<best: best=rep; tabs=[]
        if best==rep: tabs.extend(maps[(rows==rows[k]).all(1)])
    return best,np.unique(tabs,axis=0)

groups={}
for sid,(r,*core),cases in data:
    for c,extras in cases:
        for e in extras:
            pts=core+e
            d=r
            for z in e:
                if z>=3**d:
                    assert z==3**d
                    d+=1
            if len(pts)==11 and d<4: continue
            if len(pts)==12: assert d==5
            rep,tabs=canonical(pts,[2]*9+c,d)
            xs={-1} if len(pts)==12 else ({81} if d==4 else set(map(int,tabs.min(0))))
            if rep in groups: assert xs==groups[rep]
            groups[rep]=xs
rows=[]
portable=[]
for rep,xs in sorted(groups.items()):
    portable.append([rep,sorted(xs)])
    for x in sorted(xs): rows.append(rep if x<0 else rep+(512+x,))
enc=base64.b85encode(zlib.compress(json.dumps(portable,separators=(",",":")).encode(),9)).decode()
print("canonical chart groups",len(groups),"full configurations",len(rows),
      "by caps",dict(Counter(tuple(sorted((2-v//256 for v in row))[:3]) for row in rows)),flush=True)
print("canonical payload",len(enc),enc,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
int A[243][243],ng[243],dig[729][6],len6[729],p3[]={1,3,9,27,81,243,729};
int opp[729],pt[12],cap[12],m[12],vec[2][729];
vector<int> sub[729];
struct Bucket{bool ready=false;vector<unsigned char> l[13];} cache[2][729];
struct Word{int u,v,carry,need;};
struct Line{Word x,y;};
vector<Line> lines;
void init(){
 for(int i=0;i<729;i++)for(int j=0;j<6;j++){int t=dig[i][j]=i/p3[j]%3;len6[i]+=t;opp[i]+=((3-t)%3)*p3[j];}
 for(int a=0;a<243;a++)for(int b=0;b<243;b++){
  int s=0;for(int j=0;j<5;j++)s+=((dig[a][j]+dig[b][j])%3)*p3[j];A[a][b]=s;
  if(!s)ng[a]=b;
 }
 for(int h=0;h<729;h++)for(int z=0;z<729;z++){
  bool ok=true;for(int j=0;j<6;j++)ok&=dig[z][j]<=dig[h][j];
  if(ok)sub[h].push_back(z);
 }
}
Word word(int u,int v){
 int c=0;
 for(int k=0;k<5;k++){
  int t=0;for(int j=0;j<6;j++)t+=dig[u][j]*dig[pt[j]][k]+dig[v][j]*dig[pt[6+j]][k];
  assert(t%3==0);c+=(t/3%3)*p3[k];
 }
 return {u,v,c,(45-len6[u]-len6[v])/3};
}
void setup(){
 for(int s=0;s<2;s++){
  for(auto &b:cache[s])b.ready=false;
  for(int z=0;z<729;z++){
   int a=0;for(int j=0;j<6;j++)for(int k=0;k<dig[z][j];k++)a=A[a][pt[6*s+j]];
   vec[s][z]=a;
  }
 }
 vector<int> rhs[3][243];for(int v=0;v<729;v++)rhs[len6[v]%3][vec[1][v]].push_back(v);
 lines.clear();
 for(int u=0;u<729;u++)for(int v:rhs[(3-len6[u]%3)%3][ng[vec[0][u]]]){
  if(u*729+v<opp[u]*729+opp[v])lines.push_back({word(u,v),word(opp[u],opp[v])});
 }
 assert(lines.size()==364);
 stable_sort(lines.begin(),lines.end(),[](Line a,Line b){
  return min(15-a.x.need,15-a.y.need)<min(15-b.x.need,15-b.y.need);
 });
}
Bucket &bucket(int s,int h){
 auto &b=cache[s][h];if(b.ready)return b;
 bool seen[13][243]={};for(auto &a:b.l)a.clear();
 for(int z:sub[h]){
  int l=len6[z],a=vec[s][z];if(!seen[l][a]){seen[l][a]=true;b.l[l].push_back(a);}
 }
 b.ready=true;return b;
}
struct ShiftSet{unsigned char hit[243]={};int total=0;};
void collect(Word w,bool minus,ShiftSet &set){
 int code[2]={},sum[2]={};
 for(int s=0;s<2;s++)for(int j=0;j<6;j++){
  int v=dig[s?w.v:w.u][j],a=m[s*6+j];
  if(v>a)return;
  int h=(a-v)/3;code[s]+=p3[j]*h;sum[s]+=h;
 }
 if(w.need>sum[0]+sum[1])return;
 auto &b=bucket(0,code[0]);auto &c=bucket(1,code[1]);
 for(int l=max(0,w.need-sum[1]);l<=min(sum[0],w.need);l++){
  for(auto a:b.l[l]){
   auto table=A[A[w.carry][a]];
   for(auto z:c.l[w.need-l]){
    int h=table[z];if(!minus)h=ng[h];
    if(!set.hit[h]){set.hit[h]=1;if(++set.total==243)return;}
   }
  }
 }
}
int best(){
 int b=0;for(auto line:lines){
  ShiftSet s;collect(line.x,false,s);if(s.total<243)collect(line.y,true,s);
  b=max(b,s.total);if(b==243)break;
 }
 return b;
}
int main(){
 init();int id=0,t;
 while(cin>>t){
  for(int i=0;i<12;i++){
   if(i)cin>>t;
   pt[i]=t%256;cap[i]=2-t/256;
  }
  setup();
  for(int i=0;i<12;i++)m[i]=max(1,3*cap[i]);
  int low=best(),high=low;
  if(low<243){for(int i=0;i<12;i++)m[i]=3*cap[i]+2;high=best();}
  cout<<id++<<" "<<low<<" "<<high<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory(prefix="egz12-") as tmp:
    p=Path(tmp); (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    s=subprocess.run([p/"s"],input="".join(" ".join(map(str,row))+"\n" for row in rows),
                     text=True,capture_output=True,check=True)
results=[tuple(map(int,line.split())) for line in s.stdout.splitlines()]
assert len(results)==len(rows)
for caps in sorted(set(tuple(sorted(2-v//256 for v in row)[:3]) for row in rows)):
    z=[(i,l,h) for i,l,h in results if tuple(sorted(2-v//256 for v in rows[i])[:3])==caps]
    print(caps,"min-cap universal",sum(l==243 for i,l,h in z),"/",len(z),
          "max-cap best coverage histogram",dict(sorted(Counter(h for i,l,h in z).items())),
          "hard examples",[(i,l,h) for i,l,h in z if h<243][:8])
```
