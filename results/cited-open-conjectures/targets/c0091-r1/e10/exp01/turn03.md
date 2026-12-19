```python
from pathlib import Path
import subprocess

Path('fibre.hpp').write_text(r'''
#include "engine.hpp"
const int F=20736, W=324;
using FB=array<U,W>;
using Perm=array<int,6>;
int nloc[6][F];
array<int,9> loc[6][F];
int ii[6],jj[6];
inline bool bit(const FB&b,int z){return (b[z>>6]>>(z&63))&1;}
inline void ins(FB&b,int z){b[z>>6]|=1ULL<<(z&63);}
int pop(const FB&b){int m=0;for(U u:b)m+=__builtin_popcountll(u);return m;}
bool meet(const FB&a,const FB&b){for(int k=0;k<W;k++)if(a[k]&b[k])return true;return false;}
void fand(FB&a,const FB&b){for(int k=0;k<W;k++)a[k]&=b[k];}
FB act(const FB&b,int t){
 FB out{};for(int k=0;k<W;k++)for(U u=b[k];u;u&=u-1){int z=64*k+__builtin_ctzll(u);
 for(int j=0;j<nloc[t][z];j++)ins(out,loc[t][z][j]);}return out;
}
void finit(){
 int t=0;int pow4[]={1728,144,12,1};
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,t++){
  ii[t]=i;jj[t]=j;
  for(int z=0;z<F;z++){int l=z/pow4[i]%12,r=z/pow4[j]%12,a=lp[l],b=rp[l],c=lp[r],d=rp[r];
   if(b==d)continue;
   for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(b!=x&&d!=y&&__builtin_popcount((1<<a)|(1<<d)|(1<<x))==2&&__builtin_popcount((1<<c)|(1<<b)|(1<<y))==2){
    int q=z+pow4[i]*(en[b][x]-l)+pow4[j]*(en[d][y]-r);
    loc[t][z][nloc[t][z]++]=q;
   }
  }
 }
}
FB fibre(const Shore&s,const Perm&p,int idle,bool back){
 FB f{};Row r;
 int dw[7]={en[0][1],en[0][2],en[1][0],en[1][2],en[2][0],en[2][1],en[2][3]};
 r[p[4]]=0;r[p[5]]=dw[idle];if(back){r[p[4]]=revp[r[p[4]]];r[p[5]]=revp[r[p[5]]];}
 for(int z=0;z<F;z++){int q=z;for(int i=3;i>=0;i--){int l=q%12;q/=12;r[p[i]]=back?revp[l]:l;}
 if(get(s.table,ids[code(r)]))ins(f,z);}
 return f;
}
''')
Path('kernel.cpp').write_text(r'''
#include "fibre.hpp"
// At history length m retain a common lower bound for all prefixes with that suffix.
void kernel(const FB&seed,int m){
 vector<FB> a{seed};
 for(int d=0;d<m;d++){vector<FB>b;for(const FB&v:a)for(int t=0;t<6;t++)b.push_back(act(v,t));a.swap(b);}
 int N=a.size(),P=N/6;
 for(int round=1;;round++){
  auto b=a;int changed=0,lo=F,hi=0,empty=0;long sum=0;
  for(int w=0;w<N;w++)for(int t=0;t<6;t++){int e=(w%P)*6+t;if(pop(b[e]))fand(b[e],act(a[w],t));}
  for(int e=0;e<N;e++){changed+=(a[e]!=b[e]);int n=pop(b[e]);lo=min(lo,n);hi=max(hi,n);empty+=!n;sum+=n;}
  a.swap(b);
  if(round<=4 || !changed || empty){cout<<" "<<round<<":"<<lo<<"/"<<sum/N<<"/"<<hi;if(empty)cout<<"("<<empty<<" empty)";}
  if(!changed||empty)break;
 }cout<<endl;
}
int main(){init();finit();auto s=shores();load(s);Perm p{0,1,2,3,4,5};
 FB u;u.fill(~0ULL);
 for(int m=1;m<=3;m++){cout<<"universal m="<<m;kernel(u,m);}
 for(int i:{0,6,8,9})for(int h:{2,3})for(int m=1;m<=2;m++){
  auto f=fibre(s[i],p,h,false);cout<<s[i].name<<" idle="<<h<<" seed="<<pop(f)<<" m="<<m;kernel(f,m);
 }
}
''')
subprocess.run(['g++','-std=c++17','-O3','-march=native','kernel.cpp','-o','kernel'],check=True)
subprocess.run(['./kernel'],check=True)
```
