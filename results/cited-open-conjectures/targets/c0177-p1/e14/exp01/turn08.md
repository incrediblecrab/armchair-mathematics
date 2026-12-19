```python
from pathlib import Path
import tempfile, subprocess

# Exact factor reduction for the part of the ten-letter search supported
# on any three rails. A universally dominated factor can be shortened
# inside ANY word, even if its exterior uses all five rails.
cpp = r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
constexpr int P=18,N=P*P*P,B=(N+63)/64;
using Bits=array<W,B>;
struct Hash{
 size_t operator()(Bits const& b)const{
  W h=0x9e3779b97f4a7c15ull;
  for(W x:b) h=(h^x)*0x100000001b3ull;
  return h^(h>>32);
 }
};
int a[P],b[P],d[P],id[4][4][2],pw[]={1,P,P*P};
pair<int,int> letters[]={{0,1},{0,2},{1,2}};
vector<int> dest[3][N];
vector<Bits> rows;
unordered_map<Bits,int,Hash> rowid;
vector<array<int,3>> nextrow;
int intern(const Bits &v){
 auto z=rowid.emplace(v,(int)rows.size());
 if(z.second){rows.push_back(v);nextrow.push_back({-1,-1,-1});}
 return z.first->second;
}
void init(){
 int z=0;
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(x!=y)
  for(int h=(x==3||y==3);h<=1;h++){a[z]=x;b[z]=y;d[z]=h;id[x][y][h]=z++;}
 assert(z==18);
 for(int l=0;l<3;l++){auto [i,j]=letters[l];
  for(int s=0;s<N;s++){
   int u=s/pw[i]%P,v=s/pw[j]%P;
   int p=a[u],x=b[u],q=a[v],y=b[v];
   if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int dx=(p==3)+(x==3)+(y==3)+(h==3);
    int dy=(q==3)+(y==3)+(x==3)+(k==3);
    if(dx+dy-(x==3)-(y==3)>1)continue;
    if((p==2)+(x==2)+(y==2)+(h==2)>1||(q==2)+(x==2)+(y==2)+(k==2)>1)continue;
    if(d[u]+dx-(p==3)-(x==3)>1||d[v]+dy-(q==3)-(y==3)>1)continue;
    int t=s+(id[x][h][dx]-u)*pw[i]+(id[y][k][dy]-v)*pw[j];
    dest[l][s].push_back(t);
   }
  }
 }
}
// A raised flag on a non-D endpoint pair only makes future tests stricter.
// Store the upward closure of every right-hand row for exact domination.
void put(Bits &out,int s){
 int vals[8]={s},n=1;
 for(int i=0;i<3;i++)if(!d[s/pw[i]%P]){
  for(int j=0;j<n;j++) vals[n+j]=vals[j]+pw[i];
  n*=2;
 }
 for(int j=0;j<n;j++)out[vals[j]>>6]|=W(1)<<(vals[j]&63);
}
int advance(int r,int l){
 if(nextrow[r][l]>=0)return nextrow[r][l];
 Bits out{};const Bits &in=rows[r];
 for(int j=0;j<B;j++) for(W w=in[j];w;w&=w-1){
  int s=64*j+__builtin_ctzll(w);
  for(int t:dest[l][s])put(out,t);
 }
 int v=intern(out);nextrow[r][l]=v;return v;
}
unordered_map<W,bool> subsetmemo;
bool subset(int r,int s){
 if(!r||r==s)return true;
 if(!s)return false;
 W key=(W(r)<<32)|unsigned(s);
 auto it=subsetmemo.find(key);if(it!=subsetmemo.end())return it->second;
 bool ok=true;
 for(int i=0;i<B;i++)if(rows[r][i]&~rows[s][i]){ok=false;break;}
 if(subsetmemo.size()>2500000)subsetmemo.clear();
 subsetmemo.emplace(key,ok);return ok;
}
using Rel=vector<int>;
bool dominates(const Rel &longer,const Rel &shorter){
 for(int i=0;i<N;i++)if(!subset(shorter[i],longer[i]))return false;
 return true;
}
int main(){
 init();Bits empty{};assert(intern(empty)==0);
 // Fixed shuffled row order accelerates failed inclusions.
 vector<int> order(N);iota(order.begin(),order.end(),0);mt19937 rng(517);shuffle(order.begin(),order.end(),rng);
 map<string,Rel> rel;vector<string> layer;
 for(int l=0;l<3;l++){
  string w(1,'0'+l);Rel v;
  for(int s:order){Bits out{};for(int t:dest[l][s])put(out,t);v.push_back(intern(out));}
  rel.emplace(w,move(v));layer.push_back(w);
 }
 auto start=chrono::steady_clock::now();
 for(int len=2;len<=30;len++){
  vector<string> next;int checked=0,reduced=0,skip=0;string example;
  for(const string &pre:layer)for(int l=0;l<3;l++){
   string w=pre+char('0'+l);
   if(!rel.count(w.substr(1))){skip++;continue;}
   Rel v;v.reserve(N);for(int r:rel.at(pre))v.push_back(advance(r,l));
   checked++;bool hit=false;
   // A proper subsequence retaining the first and last letter suffices;
   // also try singletons. Only irreducible shorter words are needed.
   for(auto &[u,t]:rel){
    if(u.size()>=w.size() || u.front()!=w.front() || u.back()!=w.back())continue;
    size_t i=0;for(char c:w)if(i<u.size()&&u[i]==c)i++;
    if(i==u.size()&&dominates(v,t)){hit=true;if(example.empty())example=w+"->"+u;break;}
   }
   if(hit){reduced++;continue;}
   next.push_back(w);rel.emplace(w,move(v));
   if(rows.size()>170000||rel.size()>13500||
      chrono::duration<double>(chrono::steady_clock::now()-start).count()>215){
    cout<<"Partial length "<<len<<" examined "<<checked<<" left irreducible so far "<<next.size()
        <<" interned rows "<<rows.size()<<" stored relations "<<rel.size()<<endl;return 0;
   }
  }
  cout<<"length "<<len<<" tested "<<checked<<" shortened "<<reduced<<" suffix-pruned "<<skip
      <<" irreducible "<<next.size()<<" unique rows "<<rows.size()<<" example "<<example<<endl;
  if(next.empty()){cout<<"Saturated. Maximum irreducible length "<<len-1<<endl;break;}
  layer=move(next);
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"r.cpp"; e=Path(t)/"r"; s.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
