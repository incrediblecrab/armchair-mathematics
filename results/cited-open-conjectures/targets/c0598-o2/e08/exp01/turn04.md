```python
from pathlib import Path
import tempfile, subprocess, time, zlib, base64
w = Path(tempfile.mkdtemp(prefix="p6-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;
M b(int i){return 1u<<i;}
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
M pop(M&m){M t=m&-m;m^=t;return t;}
struct G{
 int n=0; M a[24]={};
 M F() const{return b(n)-1;}
 void add(M m){a[n]=m;while(m)a[ix(pop(m))]|=b(n);++n;}
 void undo(){--n;M m=a[n];while(m)a[ix(pop(m))]^=b(n);a[n]=0;}
 int deg()const{int d=0;for(int i=0;i<n;++i)d=max(d,pc(a[i]));return d;}
 M comp(M m)const{
  M s=m&-m,t=s;while(t){M x=0;while(t)x|=a[ix(pop(t))];t=x&m&~s;s|=t;}return s;
 }
 bool fold(M i,M j,M s)const{return !(a[ix(i)]&s&~(a[ix(j)]|j));}
 bool folded()const{for(M x=F();x;){M i=pop(x), y=F()^i;while(y)if(fold(i,pop(y),F()))return true;}return false;}
 bool hard(M m)const{
  while(m){M s=comp(m);m^=s;
   while(s&(s-1)){M x=s,kill=0;while(x&&!kill){M i=pop(x),y=a[ix(i)]&s;
    while(y)if(fold(i,pop(y),s)){kill=i;break;}}
    if(!kill)return true;s^=kill;
   }
  }return false;
 }
 bool path(int u)const{
  M U=a[u],ii=U;while(ii){int i=ix(pop(ii));M A=a[i],jj=A&~(U|b(u));
   while(jj){int j=ix(pop(jj));M B=a[j],kk=B&~(U|A|b(i)|b(u));
    while(kk){int k=ix(pop(kk));M C=a[k],l=U&~(A|B|C),r=C&~(U|A|B),f=F()&~(U|A|B|C);
     while(l){M e=a[ix(pop(l))];if((e&f)||(r&~e))return true;}
     while(r)if(a[ix(pop(r))]&f)return true;
    }
   }
  }return false;
 }
 using P=array<M,24>;
 string enc(const P&p)const{
  string s(1,63+n);int acc=0,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i){
   acc=acc*2+!!(a[ix(p[j])]&p[i]);if(++k==6){s+=char(63+acc);k=acc=0;}
  }if(k)s+=char(63+(acc<<(6-k)));return s;
 }
 void can(P p,int q,string&best)const{
  for(;;){int old=q;for(int t=0;t<q&&q<n;++t){P np{};int z=0;
   for(int i=0;i<q;++i){M x=p[i];if(!(x&(x-1))){np[z++]=x;continue;}
    M bins[24]={},u=0;while(x){M c=pop(x);int k=pc(a[ix(c)]&p[t]);bins[k]|=c;u|=b(k);}
    while(u)np[z++]=bins[ix(pop(u))];
   }if(z!=q){p=np;q=z;break;}
  }if(old==q)break;}
  if(q==n){auto s=enc(p);if(best.empty()||s<best)best=s;return;}
  int k=-1;for(int i=0;i<q;++i)if(pc(p[i])>1&&(k<0||pc(p[i])<pc(p[k])))k=i;
  M x=p[k];while(x){M c=pop(x),t=x;while(t){M v=pop(t);if(!((a[ix(v)]^a[ix(c)])&~(c|v)))x^=v;}
   P np=p;for(int j=q;j>k+1;--j)np[j]=p[j-1];np[k]=c;np[k+1]=p[k]^c;can(np,q+1,best);
  }
 }
 string key()const{P p{};p[0]=F();string s;can(p,1,s);return s;}
 static G dec(string s){G g;int k=0;for(int j=0;j<s[0]-63;++j){M x=0;for(int i=0;i<j;++i,++k)
  if((s[1+k/6]-63)>>(5-k%6)&1)x|=b(i);g.add(x);}return g;}
};
bool resist(const G&g,M F,int cops){
 int n=g.n,t=cops==1?1:n;M N[24],s[24][24],r[24][24],a[24][24];
 for(int i=0;i<n;++i)N[i]=g.a[i]|b(i);
 for(int i=0;i<n;++i)for(int j=0;j<t;++j){s[i][j]=F&~(N[i]|(t==1?0:N[j]));if(!s[i][j])return false;}
 for(;;){
  for(int i=0;i<n;++i)for(int j=0;j<t;++j){M x=s[i][j],m=x;while(x)m|=g.a[ix(pop(x))];r[i][j]=m;}
  for(int i=0;i<n;++i)for(int j=0;j<t;++j){M x=t==1?1:N[j],m=F;while(x&&m)m&=r[i][ix(pop(x))];a[i][j]=m;}
  bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<t;++j){M m=s[i][j],x=N[i];while(x&&m)m&=a[ix(pop(x))][j];
    if(!m)return false;ch|=s[i][j]!=m;s[i][j]=m;
  }if(!ch)return true;
 }
}
vector<string> bases(int m,int d){
 vector<string> v={"?"};
 for(int n=1;n<=m;++n){unordered_set<string> seen;
  for(auto&s:v){G g=G::dec(s);M allow=0,hi=0;int D=g.deg();
   for(int i=0;i<g.n;++i){if(pc(g.a[i])<d)allow|=b(i);if(pc(g.a[i])==D)hi|=b(i);}
   for(M x=allow;;x=(x-1)&allow){if(pc(x)<=d&&pc(x)>=D+!!(x&hi)){g.add(x);if(!g.path(n-1))seen.insert(g.key());g.undo();}if(!x)break;}
  }v.assign(seen.begin(),seen.end());
 }sort(v.begin(),v.end());return v;
}
struct Search{
 int h,D,m,L,sel[12]={}; G g,base;M F;
 vector<M> X;vector<signed char> opt;
 unsigned long long stages[12]={},seeds=0,usable=0,complete=0;
 unordered_set<string> out;
 Search(int H,int d):h(H),D(d),m(h-D-1),F(b(m)-1){}
 int pair(int i,int j){auto&o=opt[i*L+j];if(o>=0)return o;
  G t=base; M P=X[i],Q=X[j];t.add(P|b(m));o=0;
  for(M k=Q;k;)if(pc(t.a[ix(pop(k))])>=D)return 0;
  for(int e=0;e<2;++e)if(1+e+max(pc(P),pc(Q))<=D){
   t.add(Q|b(m)|(e?b(m+1):0));if(!t.path(t.n-1)&&resist(t,F,1))o|=1<<e;t.undo();
  }return o;
 }
 void dfs(int s,int lo){
  ++stages[s];if(s==D){if(g.folded()||g.comp(g.F())!=g.F())return;
   for(int i=0;i<h;++i)if(!g.hard(g.F()&~(g.a[i]|b(i))))return;
   ++complete;if(resist(g,g.F(),2))out.insert(g.key());return;
  }
  M sat=0;for(int i=0;i<g.n;++i)if(pc(g.a[i])>=D)sat|=b(i);
  for(int j=lo;j<L;++j){M x=X[j],must=0,may=0;if(x&sat)continue;
   bool ok=true;for(int i=0;i<s;++i){M z=b(m+1+i);int p=pair(sel[i],j);if(!p||(p==2&&(sat&z))){ok=false;break;}
    if(p==2)must|=z;if(p==3&&!(sat&z))may|=z;
   }if(!ok||1+pc(x)+pc(must)>D)continue;
   if(s==D-1){for(M u=F;u&&ok;){M i=pop(u),v=F^i;while(v){M k=pop(v);
    if((!(x&i)||(x&k))&&g.fold(i,k,g.F())){ok=false;break;}}}if(!ok)continue;}
   sel[s]=j;for(M t=may;;t=(t-1)&may){M z=x|b(m)|must|t;if(pc(z)<=D){g.add(z);
    if(s<2||(!g.path(g.n-1)&&resist(g,F,1)))dfs(s+1,j);g.undo();}if(!t)break;}
  }
 }
 void seed(G J){
  if(!J.hard(F))return;for(int i=0;i<m;++i)if(!J.a[i])return;
  ++seeds;J.add(0);g=base=J;X.clear();M U=0;
  for(int i=0;i<m;++i)if(pc(g.a[i])<D)U|=b(i);
  for(M x=U;x;x=(x-1)&U)if(pc(x)<D){g.add(x|b(m));if(!g.path(g.n-1)&&resist(g,F,1))X.push_back(x);g.undo();}
  if(X.empty())return;++usable;L=X.size();opt.assign(L*L,-1);dfs(0,0);
 }
};
int main(int argc,char**argv){
 int h=stoi(argv[1]),d=stoi(argv[2]);Search S(h,d);
 auto V=bases(S.m,d);for(auto&s:V)S.seed(G::dec(s));
 cout<<"h "<<h<<" actual maximum degree "<<d<<" seeds "<<S.seeds<<" usable "<<S.usable<<" stages";
 for(int i=0;i<=d;++i)cout<<" "<<S.stages[i];cout<<" tested "<<S.complete<<" fold-free cores "<<S.out.size()<<endl;
 for(auto&s:S.out)cout<<s<<endl;
}
'''
(w/"s.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-o","s","s.cpp"],cwd=w,check=True)
end=time.monotonic()+261
for h,d,lim in [(14,6,25),(14,7,50),(14,8,50),(14,3,36),(14,4,55),(14,5,50),
                (15,7,40),(16,6,40)]:
    if time.monotonic()>=end: break
    try:
        p=subprocess.run(["./s",str(h),str(d)],cwd=w,timeout=min(lim,end-time.monotonic()),
                         check=True,capture_output=True,text=True)
        print(p.stdout,flush=True)
    except subprocess.TimeoutExpired:
        print("NOT exhausted",h,d,flush=True)
```
