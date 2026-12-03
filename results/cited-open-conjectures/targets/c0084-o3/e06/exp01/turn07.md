```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using G=array<int,6>;
G e={1,0,0,1,0,0}, s[]={{1,0,-3,-1,0,1},{-1,0,3,1,0,0},{1,1,0,-1,0,0}};
int rt[][2]={{1,0},{0,1},{1,1},{2,1},{3,1},{3,2}};
int cv[][2]={{2,-3},{-1,2},{-1,3},{1,0},{1,-1},{0,1}};
G mul(G x,G y){
 auto [a,b,c,d,p,q]=x;auto [A,B,C,D,P,Q]=y;
 return {a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q};
}
int main(){
 const int bound=92;
 vector<G> F={e},g={e}; map<G,int> idx={{e,0}};
 for(unsigned i=0;i<F.size();i++)for(int j:{1,2}) {
   G h=mul(F[i],s[j]);if(find(F.begin(),F.end(),h)==F.end())F.push_back(h);
 }
 vector<int> l={0},pa={0},letter={0};
 for(int i=0;l[i]<bound;i++)for(int j=0;j<3;j++){
   G h=mul(g[i],s[j]);if(idx.count(h))continue;
   idx[h]=g.size();g.push_back(h);l.push_back(l[i]+1);pa.push_back(i);letter.push_back(j);
 }
 int n=g.size(), words=(n+63)/64;
 vector<vector<int>> down(n),cvrs(n);
 vector<vector<uint64_t>> bits(n,vector<uint64_t>(words));
 vector<array<int,2>> dom(n);
 vector<array<int,6>> line(n),dest(n);
 array<map<array<int,5>,int>,6> labels;
 auto label=[&](G h,int j){
   array<int,5> key={h[0],h[1],h[2],h[3],cv[j][0]*h[5]-cv[j][1]*h[4]};
   auto &m=labels[j];return m.emplace(key,m.size()).first->second;
 };
 for(int i=0;i<n;i++){
   for(G f:F) {
     G h=mul(f,g[i]);if(12*h[4]+h[0]+h[1]>0 && 12*h[5]+h[2]+h[3]>0)
       dom[i]={h[4],h[5]};
   }
   for(int j=0;j<6;j++){
     auto [a,b]=rt[j];auto [p,q]=cv[j];
     G r={1-p*a,-p*b,-q*a,1-q*b,0,0};
     line[i][j]=label(g[i],j);dest[i][j]=label(mul(r,g[i]),j);
   }
   bits[i][i/64]|=1ull<<(i%64);
   if(!i)continue;
   int p=pa[i],j=letter[i];down[i].push_back(p);
   for(int k:down[p])down[i].push_back(idx.at(mul(g[k],s[j])));
   for(int k:down[i])if(l[k]+1==l[i]){
     cvrs[i].push_back(k);for(int b=0;b<=k/64;b++)bits[i][b]|=bits[k][b];
   }
 }
 array<vector<int>,6> counts;
 for(int j=0;j<6;j++)counts[j].resize(labels[j].size());
 vector<int> I,deg(n),rise(n),above(n);
 map<int,long long> zeroSlack,needNoncover,detector;
 map<int,int> maxCorank;
 long long inc=0,zeros=0,fail=0,guard=0;
 int witness=-1,base=-1;
 for(int w=0;w<n;w++){
   I.clear();for(int b=0;b<=w/64;b++){
     auto z=bits[w][b];while(z){I.push_back(64*b+__builtin_ctzll(z));z&=z-1;}
   }
   inc+=I.size();for(auto&c:counts)fill(c.begin(),c.end(),0);
   for(int x:I)for(int j=0;j<6;j++)counts[j][line[x][j]]++;
   for(int x:I){
     int d=0;for(int j=0;j<6;j++)d+=counts[j][dest[x][j]];
     assert(d>=l[w]);deg[x]=d;rise[x]=999;above[x]=d>l[w];
   }
   // Only the closest positive detector matters. Try rises 1 and 3 first;
   // compute the unrestricted answer below wherever these do not suffice.
   for(auto it=I.rbegin();it!=I.rend();it++){
     int y=*it;
     if(above[y])for(int x:cvrs[y])above[x]=1;
     if(deg[y]>l[w])for(int x:cvrs[y])rise[x]=1;
   }
   auto [A,B]=dom[w];
   for(int x:I)if(deg[x]==l[w]){
     zeros++;auto [C,D]=dom[x];
     int u=2*(A-C)+B-D,v=3*(A-C)+2*(B-D),m=min(u,v);
     assert(m>=0);zeroSlack[m]++;
     if(!above[x])continue;
     if(rise[x]!=1){
       needNoncover[m]++;maxCorank[m]=max(maxCorank[m],l[w]-l[x]);
       for(int y:I)if(deg[y]>l[w] && l[y]>l[x] && l[y]-l[x]<rise[x])
         for(int j=0;j<6;j++)if(line[y][j]==dest[x][j]){
           rise[x]=l[y]-l[x];break;
         }
     }
     detector[rise[x]]++;if(rise[x]==999){fail++;if(witness<0){witness=w;base=x;}}
   }
   // Audit perpendicular inequalities omitted by an endpoint-only loss
   // estimate: if a potential line is wholly absent, record its slack.
   for(int x:I){
     auto [C,D]=dom[x];int m=min(2*(A-C)+B-D,3*(A-C)+2*(B-D));
     if(m<16)continue;
     for(int j=0;j<6;j++)if(!counts[j][dest[x][j]])guard++;
   }
 }
 auto show=[](auto &t){for(auto [k,v]:t)cout<<" "<<k<<":"<<v;cout<<"\n";};
 cout<<"length bound "<<bound<<" tops "<<n<<" incidences "<<inc<<" zeros "<<zeros<<"\n";
 cout<<"zero by min slack:";show(zeroSlack);
 cout<<"below positivity, closest upward positive rise:";show(detector);
 cout<<"needing noncover by min slack:";show(needNoncover);
 cout<<"their maximum corank by min slack:";show(maxCorank);
 cout<<"absent lines at min slack >=16: "<<guard<<" failures "<<fail<<"\n";
 if(fail){for(int i:{base,witness}){
   vector<int> z;while(i){z.push_back(letter[i]);i=pa[i];}
   for(auto k=z.rbegin();k!=z.rend();k++)cout<<*k;cout<<"\n";
 }}
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)/"scan.cpp"
    p.write_text(src)
    exe=Path(tmp)/"scan"
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
