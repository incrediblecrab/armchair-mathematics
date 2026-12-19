```python
import base64, zlib, tempfile, subprocess, time
from pathlib import Path
src=r'''
#include <bits/stdc++.h>
using namespace std;
using M=unsigned;
M b(int i){return 1u<<i;}
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M pop(M&x){M z=x&-x;x^=z;return z;}
struct G{
 int n=0; M a[24]{};
 M F()const{return b(n)-1;}
 void add(M x){a[n]=x;while(x)a[ix(pop(x))]|=b(n);++n;}
 void undo(){--n;M x=a[n];while(x)a[ix(pop(x))]^=b(n);a[n]=0;}
 int deg()const{int d=0;for(int i=0;i<n;++i)d=max(d,pc(a[i]));return d;}
 M comp(M m)const{M s=m&-m,r=s;while(r){M z=0;while(r)z|=a[ix(pop(r))];r=z&m&~s;s|=r;}return s;}
 bool hard(M m)const{while(m){M s=comp(m);m^=s;
  while(s&(s-1)){M k=0,t=s;while(t&&!k){M i=pop(t),y=a[ix(i)]&s;
   while(y){M j=pop(y);if(!(a[ix(i)]&s&~(a[ix(j)]|j))){k=i;break;}}}
   if(!k)return true;s^=k;}
 }return false;}
 bool path(int u)const{M U=a[u],ii=U;while(ii){int i=ix(pop(ii));M A=a[i],jj=A&~(U|b(u));
  while(jj){int j=ix(pop(jj));M B=a[j],kk=B&~(U|A|b(i)|b(u));
   while(kk){int k=ix(pop(kk));M C=a[k],l=U&~(A|B|C),r=C&~(U|A|B),f=F()&~(U|A|B|C);
    while(l){M e=a[ix(pop(l))];if((e&f)||(r&~e))return true;}
    while(r)if(a[ix(pop(r))]&f)return true;
   }
  }
 }return false;}
 bool res(M F,int k)const{
  M N[24],s[24][24],r[24][24],t[24][24];int nj=k==1?1:n;
  for(int i=0;i<n;++i)N[i]=a[i]|b(i);
  for(int i=0;i<n;++i)for(int j=0;j<nj;++j)if(!(s[i][j]=F&~(N[i]|(k==1?0:N[j]))))return false;
  for(;;){
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=s[i][j],m=x;while(x)m|=a[ix(pop(x))];r[i][j]=m;}
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=k==1?1:N[j],m=F;while(x&&m)m&=r[i][ix(pop(x))];t[i][j]=m;}
   bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=N[i],m=s[i][j];while(x&&m)m&=t[ix(pop(x))][j];
    if(!m)return false;ch|=m!=s[i][j];s[i][j]=m;}if(!ch)return true;
  }
 }
 using P=array<M,24>;
 string enc(const P&p)const{string s(1,63+n);int acc=0,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i){
  acc=acc*2+!!(a[ix(p[j])]&p[i]);if(++k==6){s+=char(63+acc);k=acc=0;}
 }if(k)s+=char(63+(acc<<(6-k)));return s;}
 void can(P p,int q,string&best)const{for(;;){int old=q;for(int t=0;t<q&&q<n;++t){P np{};int z=0;
  for(int i=0;i<q;++i){M x=p[i];if(!(x&(x-1))){np[z++]=x;continue;}
   M bins[24]={},u=0;while(x){M c=pop(x);int k=pc(a[ix(c)]&p[t]);bins[k]|=c;u|=b(k);}while(u)np[z++]=bins[ix(pop(u))];}
  if(z!=q){p=np;q=z;break;}}if(old==q)break;}
  if(q==n){auto s=enc(p);if(best.empty()||s<best)best=s;return;}
  int k=-1;for(int i=0;i<q;++i)if(pc(p[i])>1&&(k<0||pc(p[i])<pc(p[k])))k=i;
  M x=p[k];while(x){M c=pop(x),t=x;while(t){M v=pop(t);if(!((a[ix(v)]^a[ix(c)])&~(v|c)))x^=v;}
   P np=p;for(int j=q;j>k+1;--j)np[j]=p[j-1];np[k]=c;np[k+1]=p[k]^c;can(np,q+1,best);}
 }
 string key()const{P p{};p[0]=F();string s;can(p,1,s);return s;}
 static G dec(string s){G g;int k=0;for(int j=0;j<s[0]-63;++j){M x=0;for(int i=0;i<j;++i,++k)
  if((s[1+k/6]-63)>>(5-k%6)&1)x|=b(i);g.add(x);}return g;}
};
vector<string> bases(int m,int d){
 vector<string> rows={"?"};for(int n=1;n<=m;++n){unordered_set<string> out;
  for(auto&s:rows){G g=G::dec(s);M U=0,hi=0;int D=g.deg();
   for(int i=0;i<g.n;++i){if(pc(g.a[i])<d)U|=b(i);if(pc(g.a[i])==D)hi|=b(i);}
   for(M x=U;;x=(x-1)&U){if(pc(x)<=d&&pc(x)>=D+!!(x&hi)){g.add(x);if(!g.path(n-1))out.insert(g.key());g.undo();}if(!x)break;}
  }rows.assign(out.begin(),out.end());
 }sort(rows.begin(),rows.end());return rows;
}
struct Search{
 int h,d,m,L,sel[12]{};G g,base;M F;
 vector<M>X,components,hardC;vector<signed char> opts;set<string>out;
 int seeds=0,live=0;unsigned long long visit=0,leaves=0;
 Search(int H,int D):h(H),d(D),m(h-d-1),F(b(m)-1){}
 bool survives(G&t){for(M c:hardC)if(t.res(c,1))return true;return false;}
 int pair(int i,int j){auto&o=opts[i*L+j];if(o>=0)return o;
  G t=base; M P=X[i],Q=X[j];t.add(P|b(m));o=0;
  for(M k=Q;k;)if(pc(t.a[ix(pop(k))])>=d)return 0;
  for(int e=0;e<2;++e)if(1+e+max(pc(P),pc(Q))<=d){
   t.add(Q|b(m)|(e?b(m+1):0));if(!t.path(t.n-1)&&survives(t))o|=1<<e;t.undo();
  }return o;
 }
 void dfs(int s,const vector<int>&pool,M touched){
  ++visit;M saturated=0;
  for(int i=0;i<g.n;++i)if(pc(g.a[i])==d)saturated|=b(i);
  M frozen=s==d?g.F():saturated;
  for(M u=frozen;u;){M i=pop(u);for(M v=g.F()^i;v;){M j=pop(v);if(!(g.a[ix(i)]&~(g.a[ix(j)]|j)))return;}}
  if(s==d){
   if(g.comp(g.F())!=g.F())return;
   for(int i=0;i<h;++i)if(!g.hard(g.F()&~(g.a[i]|b(i))))return;
   ++leaves;if(g.res(g.F(),2))out.insert(g.key());return;
  }
  vector<int> legal;vector<M>forced,maybe;M cov=0,dist[24]{};
  for(int j:pool){M x=X[j],must=0,may=0;if(x&saturated)continue;
   bool ok=true;for(int i=0;i<s;++i){int op=pair(sel[i],j);M y=b(m+1+i);
    if(!op||(op==2&&(saturated&y))){ok=false;break;}if(op==2)must|=y;if(op==3&&!(saturated&y))may|=y;
   }if(!ok||1+pc(x)+pc(must)>d)continue;
   legal.push_back(j);forced.push_back(must);maybe.push_back(may);cov|=x;
   for(M z=x;z;)dist[ix(pop(z))]|=F^x;
  }
  if(legal.empty())return;
  for(M c:components)if(!(c&(touched|cov)))return;
  for(int i=0;i<m;++i)for(M z=F&~(dist[i]|b(i));z;){M j=pop(z);if(!(g.a[i]&~(g.a[ix(j)]|j)))return;}
  // Process in descending index; the mutable prefix contains exactly the masks
  // with index <= this choice. Equal masks can be reused.
  while(!legal.empty()){int j=legal.back();M x=X[j],must=forced.back(),may=maybe.back();sel[s]=j;
   for(M t=may;;t=(t-1)&may){M z=x|b(m)|must|t;if(pc(z)<=d){g.add(z);
    if(s<2||(!g.path(g.n-1)&&(s+1==d||survives(g))))dfs(s+1,legal,touched|x);g.undo();}if(!t)break;}
   legal.pop_back();forced.pop_back();maybe.pop_back();
  }
 }
 void seed(G J){
  if(J.deg()>d)return;for(int i=0;i<m;++i)if(!J.a[i])return;
  components.clear();hardC.clear();for(M y=F;y;){M c=J.comp(y);y^=c;components.push_back(c);if(J.hard(c))hardC.push_back(c);}
  if(hardC.empty())return;++seeds;J.add(0);g=base=J;X.clear();M U=0;
  for(int i=0;i<m;++i)if(pc(g.a[i])<d)U|=b(i);
  for(M x=U;x;x=(x-1)&U)if(pc(x)<d){g.add(x|b(m));if(!g.path(g.n-1)&&survives(g))X.push_back(x);g.undo();}
  if(X.empty())return;++live;L=X.size();opts.assign(L*L,-1);vector<int>pool(L);iota(pool.begin(),pool.end(),0);dfs(0,pool,0);
 }
};
int main(int argc,char**argv){
 int h=stoi(argv[1]),d=stoi(argv[2]),mod=argc>3?stoi(argv[3]):1,rem=argc>4?stoi(argv[4]):0;
 Search S(h,d);auto v=bases(S.m,d);for(size_t i=rem;i<v.size();i+=mod)S.seed(G::dec(v[i]));
 cout<<h<<" "<<d<<" shard "<<rem<<"/"<<mod<<" seeds "<<S.seeds<<" usable "<<S.live<<" visits "<<S.visit<<" game tests "<<S.leaves<<" distinct "<<S.out.size()<<endl;
 for(auto&s:S.out)cout<<s<<endl;
}
'''
print("ENGINE",base64.b64encode(zlib.compress(src.encode(),9)).decode(),flush=True)
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"q.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","q.cpp","-o","q"],cwd=p,check=True)
    stop=time.monotonic()+261
    cases=[(h,d) for h in range(10,14) for d in range(3,min(7,h-5)+1)]
    cases += [(15,3),(16,3),(15,4),(16,4),(15,7),(15,6),(15,5),(16,5),(16,6)]
    for h,d in cases:
        left=stop-time.monotonic()
        if left<1:break
        try:
            subprocess.run(["./q",str(h),str(d)],cwd=p,timeout=min(left,27),check=True)
        except subprocess.TimeoutExpired:
            print("NOT exhausted",h,d,flush=True)
```
