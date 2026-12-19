```python
from itertools import combinations
import os, shutil, subprocess, tempfile

# Tighten the score interval [17,18] for the uniform q=16 profile.
# The objective counts ordered embeddings, rather than just intervals
# attaining a large score. Its rounding cannot certify or exclude a word.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using W=array<int,40>;
mt19937_64 gen(29387411);
int B[8][8],best=99;
long long trials=0;
W record;
int pick(int n){return gen()%n;}
double ur(){return generate_canonical<double,50>(gen);}
int score(const W &w){
 int r[40],best=1;
 for(int i=39;i>=0;i--){
  r[i]=1;int l=1;
  for(int j=i+1;j<40;j++)if(B[w[i]][w[j]]){
   int prev=r[j];r[j]=max(r[j],1+l);l=max(l,1+prev);
  }
  best=max(best,l);
 }
 return best;
}
// l and r accumulate sums of z^(number of edges), counting each
// left- and right-start ordered copy respectively. Only l enters total.
double eval(const W &w,double z){
 double r[40],total=0;
 for(int i=39;i>=0;i--){
  double l=1;r[i]=1;
  for(int j=i+1;j<40;j++)if(B[w[i]][w[j]]){
   double prev=r[j];r[j]+=z*l;l+=z*prev;
  }
  total+=l;
 }
 trials++;
 return total;
}
void move1(W &w,int i,int j){
 if(i<j)rotate(w.begin()+i,w.begin()+i+1,w.begin()+j+1);
 if(i>j)rotate(w.begin()+j,w.begin()+i,w.begin()+i+1);
}
void mutate(W &w){
 int i=pick(40),j=pick(40),k=pick(16);
 if(k<6)move1(w,i,j);
 else if(k<12)swap(w[i],w[j]);
 else{
  if(i>j)swap(i,j);
  if(k<14)reverse(w.begin()+i,w.begin()+j+1);
  else rotate(w.begin()+i,w.begin()+i+pick(j-i+1),w.begin()+j+1);
 }
}
void save(const W &w){
 int s=score(w);
 if(s<best){
  best=s;record=w;
  cout<<"new "<<s<<" ";
  for(int a:w)cout<<a;
  cout<<endl;
 }
}
int main(){
 for(int a=0;a<8;a++)for(int b=0;b<8;b++)B[a][b]=min(abs(a-b),8-abs(a-b))<=2;
 W seed;
 string str="0331311331212272247457475050504506666476";
 for(int i=0;i<40;i++)seed[i]=str[i]-'0';
 vector<W> pool{seed};
 double be=eval(seed,65536.); W elite=seed;
 save(seed);
 auto end=chrono::steady_clock::now()+chrono::seconds(148);
 int restart=0,polishes=0;
 while(best>17 && chrono::steady_clock::now()<end){
  W w;
  switch(restart%7){
   case 0:w=elite;break;
   case 1:w=seed;break;
   case 2:w=seed;shuffle(w.begin(),w.end(),gen);break;
   default:w=pool[pick(pool.size())];break;
  }
  if(restart && restart%7!=2)for(int k=1+pick(10);k--;)mutate(w);
  double z=ldexp(1.,2+pick(15)),e=eval(w,z),minE=e;
  W local=w;
  int duration=15000+pick(18000);
  for(int it=0;it<duration;it++){
   W v=w;mutate(v);if(v==w)continue;
   double f=eval(v,z);
   double temp=(0.24+0.12*log2(z))*exp(-5.3*it/duration)+0.013;
   if(f<=e || log(ur())*temp < log(e/f)){w=v;e=f;}
   if(f<minE){minE=f;local=v;save(v);if(best<=17)break;}
  }
  w=local;
  if(best<=17)break;
  // Exact enumeration of a neighbourhood, not an unrestricted exclusion.
  double f=eval(w,65536.);
  for(int round=0;round<12 && best>17;round++){
   W next=w;double nf=f;
   for(int i=0;i<40;i++)for(int j=0;j<40;j++)if(i!=j){
    W v=w;move1(v,i,j);
    if(v!=w){double h=eval(v,65536.);if(h<nf){nf=h;next=v;}}
    if(i<j && w[i]!=w[j]){
     v=w;swap(v[i],v[j]);
     double h=eval(v,65536.);if(h<nf){nf=h;next=v;}
    }
   }
   if(nf==f)break;
   w=next;f=nf;save(w);
  }
  polishes++;
  if(f<be){be=f;elite=w;}
  if(score(w)<=19 && find(pool.begin(),pool.end(),w)==pool.end()){
   if(pool.size()<72)pool.push_back(w);else pool[pick(pool.size())]=w;
  }
  restart++;
 }
 cout<<"result "<<best<<" ";
 for(int a:record)cout<<a;
 cout<<" evaluations="<<trials<<" restarts="<<restart<<" polishes="<<polishes<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"uniform")
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    lines=subprocess.run([exe],text=True,capture_output=True,check=True).stdout.splitlines()
    print(*lines,sep="\n")
    _,v,w,*_=lines[-1].split()
    n=len(w)
    assert n==40 and all(w.count(str(a))==5 for a in range(8))
    def blue(i,j):
        return (int(w[i])-int(w[j]))%8 in (0,1,2,6,7)
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for h in range(1,n):
        for i in range(n-h):
            j=i+h
            L[i][j]=max(L[i][j-1],1+R[i+1][j] if blue(i,j) else 1)
            R[i][j]=max(R[i+1][j],1+L[i][j-1] if blue(i,j) else 1)
    val=max(r[-1] for r in L)
    triangles=sum(not(blue(i,j) or blue(j,k) or blue(i,k)) for i,j,k in combinations(range(n),3))
    assert val==int(v) and triangles==0
    print("verified score",val,"red triangles",triangles,
          "exact optimum" if val==17 else "upper bound; no new exclusion")
```
