```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

spec=[(61,2),(765,4),(1005,1),(15101,2),(26605,4),(68470315245,1),(45,1)]
def canon(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
pat=sorted(set(map(canon,product(range(4),repeat=4))))
lines=[]
t=0
for g,k in spec:
    n=next(n for n in range(4,12) if g<1<<(n*(n-1)//2))
    for s in range(k):
        order=[(s+j)%4 for j in range(4)]+list(range(4,n))
        adj=[[j for j in range(n) if j!=i and g>>(max(order[i],order[j])*(max(order[i],order[j])-1)//2+min(order[i],order[j]))&1] for i in range(n)]
        tab={}
        for p in pat:
            rs=set()
            for z in product(range(4),repeat=n-4):
                a=p+z
                m=[sum(1<<c for c in {a[j] for j in N}) for N in adj]
                if all(v.bit_count()>=3 for v in m[4:]):
                    rs.add(tuple(15 if v.bit_count()>=3 else v for v in m[:4]))
            tab[p]=rs
        for p in product(range(4),repeat=4):
            inv=list(dict.fromkeys(p));inv+=sorted(set(range(4))-set(inv))
            img=[sum(1<<inv[c] for c in range(4) if m>>c&1) for m in range(16)]
            for r in tab[canon(p)]:
                lines.append(" ".join(map(str,(sum(c*4**(3-j) for j,c in enumerate(p)),t,*(img[v] for v in r)))))
        t+=1

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct R{int h,m,u,k;};
vector<R> tab[256][15];
int pc(int x){return __builtin_popcount(x);}
int cap(int x){return pc(x)>=3?15:x;}
int ix(int a,int b,int c,int d){return ((a*4+b)*4+c)*4+d;}
int main(){
 int i,t,a,b,c,d;while(cin>>i>>t>>a>>b>>c>>d)tab[i][t].push_back({a,b,c,d});
 // 0..2743 are filled words; 2744..2939 have cell zero empty.
 const int N=15*196, B=(N+63)/64; using Col=array<U,B>;
 vector<vector<U>> rows(N);int ntot=0,npat=0;
 for(int p=0;p<4096;p++){
  int v[6],maxc=-1;bool norm=true;
  for(int j=0;j<6;j++){v[j]=(p>>(2*j))&3;if(v[j]>maxc+1)norm=false;maxc=max(maxc,v[j]);}
  if(!norm)continue;npat++;
  int len[6]={},step[6],off[6][16],D=1;vector<int> masks[6];
  for(int j=0;j<6;j++){
   int base=(1<<v[(j+5)%6])|(1<<v[(j+1)%6]);step[j]=D;
   for(int m=0;m<16;m++)if((m&base)==base&&cap(m)==m){
    off[j][m]=step[j]*len[j]++;masks[j].push_back(m);
   }
   D*=len[j];
  }
  vector<Col> C(D,Col{});
  for(int h=0;h<4;h++){
   int I[3];for(int j=0;j<3;j++)I[j]=ix(h,v[2*j],v[2*j+1],v[(2*j+2)%6]);
   for(int x=0;x<15;x++)for(auto a:tab[I[0]][x])
   for(int y=0;y<14;y++)for(auto b:tab[I[1]][y]){
    int s=off[1][a.u]+off[3][b.u]+off[2][cap(a.k|b.m)];
    for(int z=0;z<14;z++)for(auto c:tab[I[2]][z])if(pc(a.h|b.h|c.h)>=3){
     int q=s+off[0][cap(c.k|a.m)]+off[4][cap(b.k|c.m)]+off[5][c.u];
     int id=(x*14+y)*14+z;C[q][id>>6]|=1ULL<<(id&63);
    }
   }
  }
  for(int j=0;j<6;j++)for(int q=D-1;q>=0;q--){
   int cur=(q/step[j])%len[j],m=masks[j][cur];
   for(int k=0;k<cur;k++)if((m&masks[j][k])==masks[j][k]){
    auto& target=C[q-(cur-k)*step[j]];
    for(int b=0;b<B;b++)target[b]|=C[q][b];
   }
  }
  // Identical demand columns impose the same test for inclusion of local profiles.
  sort(C.begin(),C.end());C.erase(unique(C.begin(),C.end()),C.end());
  for(auto& col:C){
   if(ntot%64==0)for(auto&r:rows)r.push_back(0);
   U bit=1ULL<<(ntot%64);ntot++;
   for(int b=0;b<B;b++)for(U s=col[b];s;s&=s-1)rows[64*b+__builtin_ctzll(s)].back()|=bit;
  }
 }
 cout<<"six-corner normalized colorings "<<npat<<" demand columns after within-pattern dedup "<<ntot<<endl;
 for(int kind=0;kind<2;kind++){
  int begin=kind?2744:0,end=kind?2940:2744;
  vector<pair<int,int>> sz;
  for(int j=begin;j<end;j++){
   int count=0;for(U w:rows[j])count+=__builtin_popcountll(w);
   sz.push_back({count,j});
  }
  sort(sz.begin(),sz.end());vector<int> reps;
  for(auto [cnt,j]:sz){
   bool dom=false;
   for(int r:reps){
    bool sub=true;for(int z=0;z<(int)rows[j].size();z++)if(rows[r][z]&~rows[j][z]){sub=false;break;}
    if(sub){dom=true;break;}
   }
   if(!dom)reps.push_back(j);
  }
  sort(reps.begin(),reps.end());
  cout<<"hole "<<kind<<" exact patch minima "<<reps.size()<<" of "<<end-begin<<" ids:";
  for(int j:reps)cout<<" "<<j;cout<<endl;
 }
}
'''
with TemporaryDirectory() as tmp:
    w=Path(tmp);(w/"joint.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","joint.cpp","-o","joint"],cwd=w,check=True)
    subprocess.run(["./joint"],cwd=w,input="\n".join(lines),text=True,check=True)
```
