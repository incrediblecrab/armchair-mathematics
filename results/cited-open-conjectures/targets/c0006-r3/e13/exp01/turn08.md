```python
from itertools import combinations
from collections import Counter
import os, shutil, subprocess, tempfile

def certify(w):
    w=tuple(map(int,w)); n=len(w)
    blue=lambda i,j:(w[i]-w[j])%8 in (0,1,2,6,7)
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for h in range(1,n):
        for i in range(n-h):
            j=i+h
            L[i][j]=max(L[i][j-1],1+R[i+1][j] if blue(i,j) else 1)
            R[i][j]=max(R[i+1][j],1+L[i][j-1] if blue(i,j) else 1)
    triangles=sum(not(blue(i,j) or blue(i,k) or blue(j,k)) for i,j,k in combinations(range(n),3))
    return max(r[-1] for r in L),triangles

# On the support {0,2,3,5,6,7}, residues 6 and 7 have identical
# blue neighbours outside their own pair. Splitting their total t
# gives two positive slacks, 1 and t-1, rather than a concentrated one.
for q in (6,8,10,12):
    t=q//2
    w="02"*t+"3"*t+"56"*(t-1)+"57"
    x=[w.count(str(a)) for a in range(8)]
    s=[q-sum(x[(a+j)%8] for j in range(3)) for a in range(8)]
    v,tri=certify(w)
    assert len(w)==5*q//2 and s==[0,0,0,0,1,0,0,t-1] and tri==0
    print("distributed near-miss",q,w,"score",v,"red triangles",tri,flush=True)

# Obtain explicit upper bounds on the optimum for the highest-spread
# profiles themselves, including uniform q=16. Time-limited optimisation
# can establish attainment, never an exclusion or a higher lower bound.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iostream>
#include <random>
#include <string>
using namespace std;
using W=array<int,40>;
int q,n,b[8][8],best;
W bw;
double weight[42];
mt19937 gen(738211);
int pick(int n){return uniform_int_distribution<int>(0,n-1)(gen);}
double ur(){return generate_canonical<double,45>(gen);}
double energy(const W &w){
 int r[40],val=1; double sum=0;
 for(int i=n-1;i>=0;i--){
  r[i]=1;int l=1;
  for(int j=i+1;j<n;j++){
   if(b[w[i]][w[j]]){
    int prev=r[j];
    r[j]=max(r[j],l+1);
    l=max(l,prev+1);
   }
   sum+=weight[l]+weight[r[j]-1];
  }
  val=max(val,l);
 }
 if(val<best){best=val;bw=w;}
 return log2(sum);
}
void mutate(W &w){
 int i=pick(n),j=pick(n),k=pick(12);
 if(i>j)swap(i,j);
 if(k<4)swap(w[i],w[j]);
 else if(k<7)rotate(w.begin()+i,w.begin()+i+1,w.begin()+j+1);
 else if(k<9)rotate(w.begin()+i,w.begin()+j,w.begin()+j+1);
 else if(k<11)reverse(w.begin()+i,w.begin()+j+1);
 else rotate(w.begin()+i,w.begin()+i+pick(j-i+1),w.begin()+j+1);
}
int main(){
 for(int a=0;a<8;a++)for(int d=0;d<8;d++)b[a][d]=min(abs(a-d),8-abs(a-d))<=2;
 int ms,x[8];
 while(cin>>q>>ms){
  n=0;best=100;
  W base{};
  for(int a=0;a<8;a++){cin>>x[a];for(int i=0;i<x[a];i++)base[n++]=a;}
  auto end=chrono::steady_clock::now()+chrono::milliseconds(ms);
  long long tries=0;
  for(int restart=0; best>q+1 && chrono::steady_clock::now()<end;restart++){
   int sharp=1+pick(5);
   for(int i=0;i<=40;i++)weight[i]=exp2(sharp*(i-q));
   W w=base;
   if(restart && restart%3){
    w=bw;
    for(int i=0;i<2+restart%13;i++)mutate(w);
   }else if(restart)shuffle(w.begin(),w.begin()+n,gen);
   double e=energy(w);
   for(int i=0;i<16000 && best>q+1;i++){
    if(i%1024==0 && chrono::steady_clock::now()>=end)break;
    W z=w;mutate(z);
    if(z==w)continue;
    double f=energy(z),T=0.005+sharp*0.43*pow(0.018,i/16000.);
    if(f<=e || ur()<exp((e-f)/T)){w=z;e=f;}
    tries++;
   }
  }
  cout<<best<<" ";
  for(int i=0;i<n;i++)cout<<bw[i];
  cout<<" "<<tries<<endl;
 }
}
'''
jobs=[(6,(3,2,1,3,1,2,3,0),2500),
      (8,(3,2,3,2,3,2,3,2),3500),
      (10,(3,2,5,2,3,4,2,4),4500),
      (12,(4,4,4,3,4,4,4,3),6500),
      (16,(5,)*8,25000)]
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"near")
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    for q,x,ms in jobs:
        out=subprocess.run([exe],input=" ".join(map(str,(q,ms,*x)))+"\n",
                           text=True,capture_output=True,check=True).stdout.split()
        v,w,tries=int(out[0]),out[1],int(out[2])
        assert len(w)==5*q//2 and tuple(w.count(str(a)) for a in range(8))==x
        assert certify(w)==(v,0)
        print("highest spread",q,"x",x,"word",w,"exact score",v,"red triangles",0,
              "proposals",tries,"upper bound only" if v>q+1 else "matches lower bound",flush=True)
```
