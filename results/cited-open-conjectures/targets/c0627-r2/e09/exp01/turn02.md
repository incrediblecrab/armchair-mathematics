```python
from pathlib import Path
from collections import Counter
import json, shutil, subprocess

work = Path("/tmp/egz12-d0zwz9p2")
assert all((work/f"core{r}.json").is_file() for r in range(6))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int pw[7]={1,3,9,27,81,243,729}, add3[729][729], negcol[6][243];
int n,r,pt[12],cap[12],freeidx[12],nf,neg[12],bound;
unsigned weak, frameword[729];
int framelen[729];
vector<unsigned> small,medium;
int lengthof(unsigned a){return __builtin_popcount(a);}
void init(){
 for(int a=0;a<729;a++) for(int b=0;b<729;b++){
  int x=a,y=b,z=0;
  for(int j=0;j<6;j++,x/=3,y/=3) z+=(x%3+y%3)%3*pw[j];
  add3[a][b]=z;
 }
 for(int d=0;d<=5;d++)for(int x=0;x<pw[d];x++){
  int s=0,h=0,y=x;
  for(int j=1;j<=d;j++,y/=3){int v=y%3;s+=v;h+=((3-v)%3)*pw[j];}
  negcol[d][x]=h+(s+2)%3;
 }
}
bool visit(int j,int f,int l,unsigned mask){
 if(j==nf){
  if(framelen[f]<0)return false;
  l+=framelen[f];mask|=frameword[f];
  if(l==15)return true;
  if(l==3)small.push_back(mask);
  if(l==6)medium.push_back(mask);
  return false;
 }
 int i=freeidx[j], col=neg[i];
 for(int k=0;k<=cap[i];k++){
  if(visit(j+1,f,l+k,mask))return true;
  f=add3[f][col];
  mask|=1u<<(i+12*k);
 }
 return false;
}
// Status 0 means no capped witness. Words store nonzero and double masks.
int screen(){
 int p[6];fill(p,p+6,-1);nf=0;weak=0;
 for(int i=0;i<n;i++){
  int b=-1;
  if(pt[i]==0)b=0;
  for(int j=0;j<r;j++)if(pt[i]==pw[j])b=j+1;
  if(b>=0&&p[b]<0)p[b]=i;
  else freeidx[nf++]=i;
  neg[i]=negcol[r][pt[i]];
  if(cap[i]==1)weak|=1u<<i;
 }
 for(int b=0;b<=r;b++)if(p[b]<0)abort();
 for(int h=0;h<pw[r+1];h++){
  int y=h,l=0;unsigned m=0;
  for(int b=0;b<=r;b++,y/=3){
   int v=y%3,i=p[b];
   if(v>cap[i]){l=-1;break;}
   l+=v;if(v)m|=1u<<i;if(v==2)m|=1u<<(12+i);
  }
  framelen[h]=l;frameword[h]=m;
 }
 small.clear();medium.clear();
 if(visit(0,0,0,0))return 1;
 for(auto a:small){
  unsigned lo=a&4095,hi=a>>12,conflict=(lo<<12)|hi|(weak&lo);
  for(auto b:small)if(!(conflict&b))return 2;
 }
 for(auto a:small){
  unsigned lo=a&4095,hi=a>>12,conflict=(lo<<12)|hi|(weak&lo);
  for(auto b:medium)if(!(conflict&b))return 3;
 }
 return 0;
}
int main(int argc,char**argv){
 init();int c=stoi(argv[1]);ifstream in(argv[2]);ofstream out(argv[3]);
 long long counts[4]={};int l,d;
 while(in>>l>>d){
  for(int i=0;i<l;i++)in>>cap[i];
  for(int i=0;i<l;i++)in>>pt[i];
  n=l+1;cap[l]=c;
  // The affine stabilizer fixing the old span pointwise is transitive outside it.
  for(int x=0;x<pw[d]+(d<5);x++){
   bool outside=x==pw[d];r=d+outside;pt[l]=x;
   int result=outside?0:screen();
   ++counts[result];
   if(!result){
    out<<n<<" "<<r;
    for(int i=0;i<n;i++)out<<" "<<cap[i];
    for(int i=0;i<n;i++)out<<" "<<pt[i];
    out<<"\n";
   }
  }
 }
 for(auto t:counts)cout<<t<<" ";cout<<"\n";
}
'''
(work/"extend.cpp").write_text(src)
exe = work/"extend"
subprocess.run([shutil.which("g++") or "c++","-std=c++17","-O3",str(work/"extend.cpp"),"-o",str(exe)],check=True)
base = work/"nine.txt"
with base.open("w") as f:
    for r in range(6):
        for row in json.loads((work/f"core{r}.json").read_text()):
            print(9,r,*([2]*9),*row,file=f)
for c in [1,2]:
    dest=work/f"ten{c}.txt"
    p=subprocess.run([exe,str(c),base,dest],check=True,capture_output=True,text=True)
    print("added cap",c,"[open,15,3+3,3+6]",p.stdout.strip(),
          "open by rank",dict(Counter(int(line.split()[1]) for line in dest.open())),flush=True)
```
