```python
from pathlib import Path
import tempfile, subprocess

seeds = r"""
I@OZCMgs?
K?CaZaLkeg\? K?CaZaLkeg\@ K?DjdUsqmi^? K@OZLVQjMi^? KBj?~?BHIPqF
L?CPHPDQd`yWz? LsCO`KiJALhYRW L??XQdcm]t\g|_ L?C_hPBbMi\O{K L?ChaTS`~o|S|O
L@OXYhbeLQyQxB L@OZ?KhS\[ys}O L@Oi`TS`{r[p}C
M???WgWXLQyRww~?? M??G`SsXdow|u[~_? M??GaMXYjhTXlS~_? M??GbLwhlqWtuS~_?
M??GhLXYbgRJiilK? M??GiqWYjhTXlSxw? M??GjMepbpvIuW~_? M??HiidpbpvIugyo?
M?CGjLwhlqWtuS~_? M?CPHPDQcfte|S}g? M?CPHPDQdivSs{zK? M?C_X`BTBOOZdIiK?
M?Ca?\pdlTYhyS~_? M?CaC?NKqiTPrC{G? M?CaC?NTRQQpic{w? M?CaYhg[CZquiskw?
M?CaYiLdbPuXyS{g? M?KqIPRWsirQhXii? M?TclOTIaFpe{B{K? M@Q?wxdXdQtSsTsi?
M@Q?xXSXCrtUssww? M@Q?xXUXSstKsYwd? MBj@IQOHYTqZFwww? MG??WgWg}w|k|g}o?
MK??GPRVDEtcNoro? MK??GPRVDEtcNoro_ MK??GTThQstSNOr__ MKN???@?gE@~S}g}? M_C_X`L[cmTWtLyM?
N???WgWW|FZbzW|g^W? N???WgWW|FzbzW|g^W? N??@IGhSkUq[^BnSZs? N??GWddhUINRmiuk^g?
N??G`KwPiqON^`xi^I? N??G`KwPiqTRlEqwyk_ N??G`KwPjSUbqxtY^I? N??G`TTXdLWwmLuU^o?
N??GbMep_{NFmUuY^o? N??GgpbguENbnIvK\w? N??GgpiieS[w\UlYYm? N??GhGwURSO^tYxk^W?
N??GjIcpFSBn]kmsZ[? N??GjTsiliXTtS}_^_? N??GjUiq_wMflUtY^P? N??GjUiqbhuitW}_^_G
N??GpOsTTKw{uYyk]w? N??GphSXdLWwmLuU\[? N??Ha`_B{Nvkvgzo^B? N??Ha`_`{VnbnWvg\w?
N??PALYZCutkr_k[~o? N??PYXwh]LVHuc{o^_? N??XP`F]CNvEuozO]o? N??XP`HSbGPJcihKWw?
N??XPa?_Avlm\kps^CG N??XPa?_Ivlm\kps^CG N??XPbZzVkGwm@pp~?o N??XYdcclINBmWui\i?
N??`QYKTkmNDmSv_][? N??a@SqRIiPtdsmeZk? N??qb?zVR[OFbobp^?o N??qb?zVR[OFbobp~?o
N?@KQdadLIBDISL`~?o N?@dE?NDwpnXnQva^E? N?@dE?NEG~NYnSvc]F? N?@|uoGCGpk^h]pm^E?
N?CGjLwhlqWtuSy_]_G N?CPITkjU[ULsk|O^O? N?CXHOoPYTIW`ZalQZ? N?CXIGhSkUq[zD|I^W?
N?C_?kiRdcysyorY]M? N?Ca?[UYJaTTrIksyi_ N?Ca?[qTBOPvkutY\M? N?Ca?[qTBOQviurY]M?
N?Ca?[qTZRQpicrH}Go N?Ca?kiRCltYrW{[^o? N?CaYhg[CZquiskw^_? N?Ca[WrTRQQpictI|E_
N?ChaTS`|RYp}Cyg]g? N?LR?A?LyvLk_^bo}KG N?LR?ccQCdsjqZb{]M? N?LRC??_Hnj]Z[bk]KG
N?LRCA?_Hnj]Z[bs]KG N?QAjIXi_acTN@NAW@w N?a?GStTRIFRUiYk]W? N?ee@dSY@diiYWbbp}?
N@HI_SSWCTqiwZh{ZM? N@O??KhSSDbpjctg[h_ N@O??p__{JDrTefg[w? N@OWrDc`|TTgshtQ^A?
NBj??CBFW|l{lwuw[Z? NBj@HGcQYTHWcZclQZ? NBjB\jW?ww?^FFwE{Bg NG?GOcSWjITNleuiZi?
NK??AlYVDLtYjWN_XoG NK?GXfALMIJ[iwVEtb_ NK?GXfAT\JFSqoVBtao N?]uf?N{?@aHGbPBp@w
O??G_|e]DKvCpduI\WFi? O?CO`KiJALhYRWkByMF[? O?Ca?[qTBOONdaicXcFa? O?CaAA@__^e]TKYKQwLUC
"""
src=r'''
#include <bits/stdc++.h>
using namespace std;
using M=unsigned; using U=unsigned long long;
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
 bool folded()const{for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j&&!(a[i]&~(a[j]|b(j))))return true;return false;}
 bool path(int u)const{M U=a[u],ii=U;while(ii){int i=ix(pop(ii));M A=a[i],jj=A&~(U|b(u));
  while(jj){int j=ix(pop(jj));M B=a[j],kk=B&~(U|A|b(i)|b(u));
   while(kk){int k=ix(pop(kk));M C=a[k],l=U&~(A|B|C),r=C&~(U|A|B),f=F()&~(U|A|B|C);
    while(l){M e=a[ix(pop(l))];if((e&f)||(r&~e))return true;}
    while(r)if(a[ix(pop(r))]&f)return true;
   }
  }
 }return false;}
 // Factor the universal independent cop moves along ordered tuple coordinates.
 vector<M> states(int h,int k)const{
  M N[24],Fh=b(h)-1;int z=1;for(int i=0;i<k;++i)z*=n;
  vector<M>s(z),t(z),u(z);
  for(int i=0;i<n;++i)N[i]=a[i]|b(i);
  for(int i=0;i<z;++i){M v=Fh;for(int j=0,p=i;j<k;++j,p/=n)v&=~N[p%n];if(!(s[i]=v))return {};}
  for(;;){
   for(int i=0;i<z;++i){M x=s[i],m=x;while(x)m|=a[ix(pop(x))];t[i]=m;}
   for(int j=0,stride=1;j<k;++j,stride*=n){
    for(int i=0;i<z;++i){int v=(i/stride)%n,base=i-v*stride;M x=N[v],m=Fh;
     while(x&&m)m&=t[base+stride*ix(pop(x))];u[i]=m;}
    t.swap(u);
   }
   bool ch=false;for(int i=0;i<z;++i){M m=s[i]&t[i];if(!m)return {};ch|=m!=s[i];s[i]=m;}if(!ch)return s;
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
set<string> cat[17],ff[17];
void foldedExtensions(G g,int d){
 if(g.deg()>d)return;M U=0;for(int i=0;i<g.n;++i)if(pc(g.a[i])<d)U|=b(i);
 vector<unsigned char> used(b(g.n));for(int i=0;i<g.n;++i){M m=U&(g.a[i]|b(i));
  for(M x=m;x;x=(x-1)&m)if(!used[x]&&pc(x)<=d){used[x]=1;g.add(x);
   if(!g.path(g.n-1))cat[g.n].insert(g.key());g.undo();}
 }
}
struct Test{
 int h,d,sel[10]{};U cores=0,empty=0,after=0,endpoint=0,pathok=0,surv=0,hosts=0,legalpairs=0,forcedpairs=0,win=0;
 U stages[10]{};G g;vector<M>X;vector<vector<int>>opt;
 Test(int H,int D):h(H),d(D){}
 void pack(int s,int lo){
  ++stages[s];if(s==d){auto S=g.states(g.n,3);if(S.empty()){++win;return;}
   int n=g.n,cnt=0,states=0;for(int i=0;i<n;++i)for(int j=i;j<n;++j)for(int k=j;k<n;++k){++cnt;states+=pc(S[i+n*(j+n*k)]);}
   int paths=0;for(M t=63,lim=b(n);t<lim;){int ends=0,mid=0;for(M m=t;m;){int deg=pc(g.a[ix(pop(m))]&t);ends+=deg==1;mid+=deg==2;}
    if(ends==2&&mid==4){M x=t&-t,r=x;while(r){M z=0;while(r)z|=g.a[ix(pop(r))];r=z&t&~x;x|=r;}paths+=x==t;}
    M c=t&-t,r=t+c;t=(((r^t)>>2)/c)|r;}
   cout<<"CANDIDATE "<<g.key()<<" induced P6 subsets "<<paths<<" openings "<<cnt<<" states "<<states<<endl;return;
  }
  M sat=0;for(int i=0;i<g.n;++i)if(pc(g.a[i])>=d)sat|=b(i);
  for(int j=lo;j<(int)X.size();++j){M x=X[j],must=0,may=0;if(x&sat)continue;
   bool ok=true;for(int i=0;i<s;++i){int o=opt[sel[i]][j];M y=b(h+1+i);
    if(!o||(o==2&&(sat&y))){ok=false;break;}if(o==2)must|=y;if(o==3&&!(sat&y))may|=y;}
   if(!ok||1+pc(x)+pc(must)>d)continue;sel[s]=j;
   for(M t=may;;t=(t-1)&may){M z=x|b(h)|must|t;if(pc(z)<=d){g.add(z);
    if(s<2||!g.path(g.n-1))pack(s+1,j);g.undo();}if(!t)break;}
  }
 }
 void test(const string&row){g=G::dec(row);if(g.deg()>d)return;++cores;M U=0;
  for(int i=0;i<h;++i)if(pc(g.a[i])<d)U|=b(i);
  vector<pair<M,M>>Q;for(int i=0;i<h;++i)for(M jj=g.a[i];jj;){M j=pop(jj);for(M kk=g.a[ix(j)]&~(b(i)|g.a[i]);kk;){M k=pop(kk);
   for(M ll=g.a[ix(k)]&~(b(i)|j|g.a[i]|g.a[ix(j)]);ll;){M l=pop(ll);Q.emplace_back(b(i),j|k|l);}
  }}
  for(;;){M old=U;for(auto [i,t]:Q)if(!(U&t))U&=~i;if(old==U)break;}if(!U){++empty;return;}
  g.add(0);X.clear();for(M x=U;x;x=(x-1)&U)if(pc(x)<d){++after;bool ok=true;
   for(auto [i,t]:Q)if((x&i)&&!(x&t)){ok=false;break;}if(!ok)continue;++endpoint;g.add(x|b(h));
   if(!g.path(g.n-1)){++pathok;if(!g.states(h,2).empty())X.push_back(x);}g.undo();}
  if(X.empty())return;++hosts;surv+=X.size();sort(X.begin(),X.end());int L=X.size();opt.assign(L,vector<int>(L));
  for(int i=0;i<L;++i){g.add(X[i]|b(h));for(int j=i;j<L;++j){
   for(int e=0;e<2;++e){g.add(X[j]|b(h)|(e?b(h+1):0));
    if(g.deg()<=d&&!g.path(g.n-1))opt[i][j]|=1<<e;g.undo();}
   legalpairs+=!!opt[i][j];forcedpairs+=opt[i][j]==2;
  }g.undo();}
  ULLONG_MAX;pack(0,0);
 }
 void report(){cout<<"(d,h)=("<<d<<","<<h<<") cores "<<cores<<" empty U "<<empty<<" masks after U "<<after<<" endpoint "<<endpoint
 <<" single P6-free "<<pathok<<" confined survivors "<<surv<<" on "<<hosts<<" hosts; feasible pairs "<<legalpairs<<" forced "<<forcedpairs
 <<"; packing stages";for(int i=0;i<=d;++i)cout<<" "<<stages[i];cout<<"; three-cop wins "<<win<<endl;}
};
int main(){
 string s;while(cin>>s){G g=G::dec(s);assert(!g.folded()&&g.key()==s&&!g.states(g.n,2).empty());
  for(int i=0;i<g.n;++i)assert(!g.path(i));ff[g.n].insert(s);cat[g.n].insert(s);}
 for(int h=10;h<=16;++h){if(h>10)for(auto&s:cat[h-1])foldedExtensions(G::dec(s),h==16?6:7);
  map<int,pair<int,int>> counts;for(auto&s:cat[h]){auto&c=counts[G::dec(s).deg()];if(ff[h].count(s))++c.first;else ++c.second;}
  cout<<"h "<<h<<" (actual degree,fold-free,folded)";for(auto [d,c]:counts)cout<<" ("<<d<<","<<c.first<<","<<c.second<<")";cout<<endl;
  if(h>=14){Test t(h,22-h);for(auto&s:(h==14?ff[h]:cat[h]))t.test(s);t.report();}
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"fold.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","fold.cpp","-o","fold"],cwd=p,check=True)
    subprocess.run(["./fold"],input=seeds,text=True,cwd=p,timeout=265,check=True)
```
