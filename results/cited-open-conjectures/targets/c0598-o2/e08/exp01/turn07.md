```python
from pathlib import Path
import tempfile, subprocess, networkx as nx

rows = r"""M?C_X`BTBOOZdIiK? M?CaC?NKqiTPrC{G?
M@Q?wxdXdQtSsTsi? M??HiidpbpvIugyo?
MhEGCdIQaShTQkH_? MhEGDUiualIxl_Z_? MhEGDUiualIwl_Z_? MhEGDUjualIxl_Z_?
MhEGCeiu`Kisl_Zo? MhEGCeQQiUTOHsT_? MhEGCeQQiUTOH}T_?
MlEGEUiUdKioLoZ_? MlEGEUiUdKisLoZ_? MlEGCERqqsSxLcZg? MlEG?fIUtKioLwZ_? MlEGCfIUdKioLgZo?
MheODTYhimHoJ`Z_? MheOCfQiasSpTcZo?
MhT@G@TlPYHYiwfo? MhT@G@TlTYHYiwfo? MHhGgBTFVEd[uoho? MHhGg?dtOy[XIsUo?
MhEK_APcTQIgQsHw_ MhEK_BXTTiHXisHw? MhEK_BXlQUtWHwTp?
MhEK_AhTQUHWHpHq? MhEK_APiQiHWQwHx? Mhogg?xHSy[XUsPw?""".split()
rows.append(nx.to_graph6_bytes(nx.petersen_graph(),header=False).decode().strip())

src=r'''
#include <bits/stdc++.h>
using namespace std;
using M=unsigned;
M b(int i){return 1u<<i;}
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M pop(M&x){M y=x&-x;x^=y;return y;}
struct G{
 int n=0; M a[20]{};
 M F()const{return b(n)-1;}
 void add(M x){a[n]=x;for(M y=x;y;)a[ix(pop(y))]|=b(n);n++;}
 void undo(){--n;for(M y=a[n];y;)a[ix(pop(y))]^=b(n);a[n]=0;}
 G omit(int v)const{G z;for(int i=0;i<n;++i)if(i!=v){
  M x=a[i]&(b(i)-1);z.add((x&(b(v)-1))|((x>>(v+1))<<v));
 }return z;}
 int degree()const{int e=0;for(int i=0;i<n;++i)e=max(e,pc(a[i]));return e;}
 M comp(M m)const{M s=m&-m,r=s;while(r){M z=0;while(r)z|=a[ix(pop(r))];r=z&m&~s;s|=r;}return s;}
 bool folded()const{for(int i=0;i<n;i++)for(int j=0;j<n;j++)
  if(i!=j&&!(a[i]&~(a[j]|b(j))))return true;return false;}
 bool hard(M m)const{while(m){M s=comp(m);m^=s;
  while(s&(s-1)){M k=0,t=s;while(t&&!k){M i=pop(t),y=a[ix(i)]&s;
   while(y){M j=pop(y);if(!(a[ix(i)]&s&~(a[ix(j)]|j))){k=i;break;}}}
   if(!k)return true;s^=k;}
 }return false;}
 bool p6(int u)const{M U=a[u],ii=U;while(ii){int i=ix(pop(ii));M A=a[i],jj=A&~(U|b(u));
  while(jj){int j=ix(pop(jj));M B=a[j],kk=B&~(U|A|b(i)|b(u));
   while(kk){int k=ix(pop(kk));M C=a[k],l=U&~(A|B|C),r=C&~(U|A|B),f=F()&~(U|A|B|C);
    while(l){M e=a[ix(pop(l))];if((e&f)||(r&~e))return true;}
    while(r)if(a[ix(pop(r))]&f)return true;
   }
  }
 }return false;}
 bool res(int h)const{M F=b(h)-1,N[20],s[20][20],r[20][20],t[20][20];
  for(int i=0;i<n;++i)N[i]=a[i]|b(i);
  for(int i=0;i<n;++i)for(int j=0;j<=i;++j)if(!(s[i][j]=F&~(N[i]|N[j])))return false;
  for(;;){
   for(int i=0;i<n;++i)for(int j=0;j<=i;++j){M x=s[i][j],m=x;while(x)m|=a[ix(pop(x))];r[i][j]=r[j][i]=m;}
   for(int i=0;i<n;++i)for(int j=0;j<n;++j){M x=N[j],m=F;while(x&&m)m&=r[i][ix(pop(x))];t[i][j]=m;}
   bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){M x=N[i],m=s[i][j];while(x&&m)m&=t[ix(pop(x))][j];
    if(!m)return false;ch|=m!=s[i][j];s[i][j]=m;}if(!ch)return true;
  }
 }
 using P=array<M,20>;
 string enc(const P&p)const{string s(1,63+n);int acc=0,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i){
  acc=acc*2+!!(a[ix(p[j])]&p[i]);if(++k==6){s+=char(63+acc);k=acc=0;}
 }if(k)s+=char(63+(acc<<(6-k)));return s;}
 void can(P p,int q,string&best)const{for(;;){int old=q;for(int t=0;t<q&&q<n;++t){P np{};int z=0;
  for(int i=0;i<q;++i){M x=p[i];if(!(x&(x-1))){np[z++]=x;continue;}
   M bins[20]={},u=0;while(x){M c=pop(x);int k=pc(a[ix(c)]&p[t]);bins[k]|=c;u|=b(k);}while(u)np[z++]=bins[ix(pop(u))];}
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
unordered_set<string> cat[17],ff[17],parents[17];
void verify(G&g,bool onlyFF){
 if(g.comp(g.F())!=g.F())return;
 bool folded=g.folded();if(onlyFF&&folded)return;
 for(int i=0;i<g.n;++i)if(!g.hard(g.F()&~(b(i)|g.a[i])))return;
 string s=g.key();if(cat[g.n].count(s))return;
 if(g.res(g.n)){cat[g.n].insert(s);if(!folded)ff[g.n].insert(s);}
}
void ext(G g,int d,bool onlyFF){
 if(g.degree()>d)return;
 M U=0;for(int i=0;i<g.n;++i)if(pc(g.a[i])<d)U|=b(i);
 for(M x=U;x;x=(x-1)&U)if(pc(x)<=d){
  if(onlyFF){bool dominated=false;for(int i=0;i<g.n;++i)if(!(x&~(g.a[i]|b(i)))){dominated=true;break;}
   if(dominated)continue;}
  g.add(x);if(!g.p6(g.n-1))verify(g,onlyFF);g.undo();
 }
}
void census(int h){map<pair<int,bool>,int> t;for(auto&s:cat[h])t[{G::dec(s).degree(),!!ff[h].count(s)}]++;
 cout<<"h="<<h<<" catalog (core degree,fold-free,count):";for(auto&a:t)cout<<" ("<<a.first.first<<","<<a.first.second<<","<<a.second<<")";cout<<endl;}
void test(int h,int d){
 unsigned long long tested=0,empty=0,maskct=0,endpoint=0,pathok=0,surv=0;vector<string> hits;
 for(auto&s:cat[h]){
  G g=G::dec(s);if(g.degree()>d||(h==14&&!ff[h].count(s)))continue;++tested;
  M U=0;for(int i=0;i<h;++i)if(pc(g.a[i])<d)U|=b(i);
  vector<pair<M,M>> Q;
  for(int i=0;i<h;++i)for(M j0=g.a[i];j0;){M j=pop(j0);for(M k0=g.a[ix(j)]&~(b(i)|g.a[i]);k0;){
   M k=pop(k0);for(M l0=g.a[ix(k)]&~(b(i)|j|g.a[i]|g.a[ix(j)]);l0;){
    M l=pop(l0);Q.emplace_back(b(i),j|k|l);}
  }}
  for(;;){M old=U;for(auto [i,t]:Q)if(!(U&t))U&=~i;if(old==U)break;}
  if(!U){++empty;continue;}
  g.add(0);int hs=0;
  for(M x=U;x;x=(x-1)&U)if(pc(x)<d){++maskct;bool pass=true;for(auto [i,t]:Q)if((x&i)&&!(x&t)){pass=false;break;}
   if(!pass)continue;++endpoint;g.add(x|b(h));if(!g.p6(h+1)){++pathok;if(g.res(h)){++surv;++hs;}}g.undo();}
  if(hs)hits.push_back(s+":"+to_string(hs));
 }
 sort(hits.begin(),hits.end());cout<<"ambient "<<d<<" h "<<h<<" tested "<<tested<<" emptyU "<<empty<<" afterU "<<maskct
 <<" endpoint "<<endpoint<<" path "<<pathok<<" confined "<<surv<<" cores with survivors "<<hits.size()<<endl;
 for(auto&s:hits)cout<<s<<" ";cout<<endl;
}
int main(){
 string s;while(cin>>s){G g=G::dec(s);verify(g,false);}
 for(int h=11;h<=16;++h){
  int d=h==16?6:7;
  for(auto&t:cat[h-1])ext(G::dec(t),d,false);
  unordered_set<string> processed;
  for(;;){vector<string> next;for(auto&t:ff[h])if(!processed.count(t))next.push_back(t);if(next.empty())break;
   for(auto&t:next){processed.insert(t);G g=G::dec(t);for(int i=0;i<h;++i){
    G p=g.omit(i);if(parents[h].insert(p.key()).second)ext(p,d,true);
   }}
  }
  census(h);
  if(h<=13||h==14||h==15||h==16){vector<string> dump(ff[h].begin(),ff[h].end());sort(dump.begin(),dump.end());
   cout<<"FF"<<h;for(auto&t:dump)cout<<" "<<t;cout<<endl;}
  if(h>=14)test(h,22-h);
 }
}
'''
with tempfile.TemporaryDirectory(prefix="core23-") as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    try:
        subprocess.run(["./s"],input="\n".join(rows),text=True,cwd=p,timeout=269,check=True)
    except subprocess.TimeoutExpired:
        print("Time limit; only printed levels are complete for this generation method.")
```
