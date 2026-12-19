```python
from pathlib import Path
import tempfile, subprocess

# Three active rails. Keep the two untouched rails completely unchanged.
# At the left cut request low colours on the three active edges. After
# normalising the first letter to 01 and the low colour on rail 2 to A,
# exactly two initial rows can survive; the other two are global A/B flips.
# Retain ALL possible output signatures, not just low outputs.
cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int N=5832,B=(N+63)/64,P=18,pw[]={1,18,324};
using Bits=array<W,B>;
int a[P],b[P],d[P],id[4][4][2],pe[6][N],flip_[N],low[2][8];
array<pair<int,int>,3> ls={{{0,1},{0,2},{1,2}}};
vector<int> dest[3][N];
struct Hash{size_t operator()(Bits const& v)const{
 W h=1469598103934665603ull;for(W x:v)h=(h^x)*1099511628211ull;return h^(h>>32);
}};
unordered_map<Bits,int,Hash> ids;
vector<Bits> rows;
vector<int> mass;
vector<array<int,3>> after;
vector<array<int,6>> per;
int intern(const Bits &v){
 auto z=ids.emplace(v,rows.size());if(z.second){
  rows.push_back(v);int c=0;for(W x:v)c+=__builtin_popcountll(x);mass.push_back(c);
  after.push_back({-1,-1,-1});per.push_back({-1,-1,-1,-1,-1,-1});
 }return z.first->second;
}
void put(Bits &out,int s){
 int h[8]={s},l=1;
 for(int i=0;i<3;i++)if(!d[s/pw[i]%P]){
  for(int j=0;j<l;j++)h[l+j]=h[j]+pw[i];
  l*=2;
 }
 for(int j=0;j<l;j++)out[h[j]>>6]|=W(1)<<(h[j]&63);
}
void init(){
 int z=0;
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(x!=y)
 for(int h=(x==3||y==3);h<2;h++){a[z]=x;b[z]=y;d[z]=h;id[x][y][h]=z++;}
 for(int c=0;c<2;c++)for(int m=0;m<8;m++)for(int i=0;i<3;i++){
  int x=m>>i&1;low[c][m]+=pw[i]*id[x][x^1][c];
 }
 array<int,3> p={0,1,2};int j=0;
 do{
  for(int s=0;s<N;s++)for(int i=0;i<3;i++)pe[j][s]+=s/pw[i]%P*pw[p[i]];
  j++;
 }while(next_permutation(p.begin(),p.end()));
 for(int s=0;s<N;s++)for(int i=0;i<3;i++){
  int t=s/pw[i]%P;
  flip_[s]+=pw[i]*id[a[t]<2?a[t]^1:a[t]][b[t]<2?b[t]^1:b[t]][d[t]];
 }
 for(int l=0;l<3;l++){auto [i,j]=ls[l];
  for(int s=0;s<N;s++){
   int u=s/pw[i]%P,v=s/pw[j]%P,p=a[u],x=b[u],q=a[v],y=b[v];if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int dx=(p==3)+(x==3)+(y==3)+(h==3),dy=(q==3)+(y==3)+(x==3)+(k==3);
    if(dx+dy-(x==3)-(y==3)>1)continue;
    if((p==2)+(x==2)+(y==2)+(h==2)>1||(q==2)+(x==2)+(y==2)+(k==2)>1)continue;
    if(d[u]+dx-(p==3)-(x==3)>1||d[v]+dy-(q==3)-(y==3)>1)continue;
    dest[l][s].push_back(s+(id[x][h][dx]-u)*pw[i]+(id[y][k][dy]-v)*pw[j]);
   }
  }
 }
 Bits empty{};assert(intern(empty)==0);
}
int advance(int r,int l){
 if(after[r][l]>=0)return after[r][l];
 Bits out{};for(int j=0;j<B;j++)for(W w=rows[r][j];w;w&=w-1)
  for(int t:dest[l][64*j+__builtin_ctzll(w)])put(out,t);
 int h=intern(out);after[r][l]=h;return h;
}
int reperm(int r,int p){
 if(per[r][p]>=0)return per[r][p];
 Bits out{};for(int j=0;j<B;j++)for(W w=rows[r][j];w;w&=w-1){
  int t=pe[p][64*j+__builtin_ctzll(w)];out[t/64]|=W(1)<<(t%64);
 }
 int h=intern(out);per[r][p]=h;return h;
}
unordered_map<W,bool> cache;
bool sub(int x,int y){
 if(x==y||!x)return true;
 if(mass[x]>mass[y])return false;
 W k=(W(x)<<32)|unsigned(y);
 auto it=cache.find(k);if(it!=cache.end())return it->second;
 bool ok=true;for(int i=0;i<B;i++)if(rows[x][i]&~rows[y][i]){ok=false;break;}
 if(cache.size()>1800000)cache.clear();
 cache.emplace(k,ok);return ok;
}
using Pair=array<int,2>;
Pair canonical(Pair in){
 Pair best={INT_MAX,INT_MAX};for(int p=0;p<6;p++){
  Pair t={reperm(in[0],p),reperm(in[1],p)};
  if(t[0]>t[1])swap(t[0],t[1]);best=min(best,t);
 }
 return best;
}
bool covered(Pair small,Pair large){
 for(int p=0;p<6;p++){
  int a=reperm(large[0],p),b=reperm(large[1],p);
  if((sub(small[0],a)&&sub(small[1],b))||(sub(small[0],b)&&sub(small[1],a)))return true;
 }return false;
}
struct Node{Pair r;string word;bool live=true;};
void test(int flag){
 vector<Node> nodes;deque<int> work;map<Pair,int> already;
 Pair start;
 for(int i=0;i<2;i++){
  Bits o{};put(o,low[flag][1+i]);start[i]=advance(intern(o),0);
 }
 // Store orbit keys separately; expand rows in the physical coordinates of
 // their representative words so the printed predecessor words are literal.
 auto add=[&](Pair r,string w){
  Pair k=canonical(r);if(already.count(k))return;
  already[k]=1;
  for(auto &v:nodes)if(v.live&&covered(v.r,r))return;
  for(auto &v:nodes)if(v.live&&covered(r,v.r))v.live=false;
  work.push_back(nodes.size());nodes.push_back({r,w,true});
 };
 add(start,"0");int expanded=0;size_t depth=1;
 auto t0=chrono::steady_clock::now();
 while(!work.empty()){
  auto t=work.front();work.pop_front();if(!nodes[t].live)continue;
  Pair r=nodes[t].r;string w=nodes[t].word;depth=max(depth,w.size());expanded++;
  for(int l=0;l<3;l++)add({advance(r[0],l),advance(r[1],l)},w+char('0'+l));
  if(nodes.size()>40000||rows.size()>140000||chrono::duration<double>(chrono::steady_clock::now()-t0).count()>110)break;
 }
 vector<string> minimal;map<pair<int,int>,int> counts;int no_low=0,empty=0;string ex,ex2;
 for(auto &v:nodes)if(v.live){
  minimal.push_back(v.word);counts[minmax(mass[v.r[0]],mass[v.r[1]])]++;
  bool ok=false;for(int r:v.r)for(int m=0;m<8;m++){
   int s=low[flag][m];ok|=bool(rows[r][s>>6]>>(s&63)&1);
  }
  if(!ok){no_low++;if(ex.empty())ex=v.word;}
  if(v.r[0]==0&&v.r[1]==0){empty++;ex2=v.word;}
 }
 cout<<"start/end low D-flag "<<flag<<" saturated "<<work.empty()<<" expanded "<<expanded
     <<" visited orbits "<<already.size()<<" maximal expanded length "<<depth<<" final antichain "<<minimal.size()
     <<" no low-to-low route "<<no_low<<" example "<<ex<<" both full rows dead "<<empty<<" example "<<ex2<<endl;
 if(minimal.size()<1500){cout<<"Basis words:";for(auto &w:minimal)cout<<" "<<w;cout<<endl;}
}
int main(){init();test(1);test(0);}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"r.cpp"; e=Path(t)/"r"; s.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
