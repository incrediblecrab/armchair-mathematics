```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
from scipy.optimize import linprog

# Full tallest-plane shards at m=10; no skew-mark assumption. Keep
# unknown exterior binary lines free. For each internal line enumerate
# all distributions of its 3 units of plane headroom. Buy the internal
# star/matching inequalities when this improves the joint bound.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1) or "empty"
pt=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(pt,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(pt,3) if not any(sub(sum(t),h) for h in quad)})
F=L+H; ix={s:j for j,s in enumerate(F)}
fl=[0]+pt+F+[255]
def image(s,g): return sum(1<<g[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,g) for s in F} for g in permutations(range(8))
     if {image(s,g) for s in quad}==quad]
rows=set()
def row(terms):
    z=Counter();r=0
    for s,w in terms:
        if s==255:r-=13*w
        elif s in ix:z[ix[s]]+=w
    return r,tuple(sorted((j,w) for j,w in z.items() if w))
for U in [0]+pt+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                rr=row([(s,1) for s in x]+[(U,1-len(x)),(G,-1)])
                if rr[1]:rows.add(rr)
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
for q in pt:
    for planes in combinations([h for h in H if h&q],3):
        cover={s:sum(bool(s&h) for h in planes) for s in pt if s!=q}
        if max(cover.values())<=2 and all(i&j!=q for i,j in combinations(planes,2)):
            rows.add(row([(h,1) for h in planes]+[(q|s,2-n) for s,n in cover.items()]+[(255,-2)]))

def exact_check(vals):
    h=dict(zip(F,vals));h.update({s:0 for s in [0]+pt});h[255]=13
    cuts=[];wits=[]
    for u in fl:
        for g in fl:
            if u==g or not sub(u,g):continue
            ats=[q for q in pt if (g^u)&q];total=h[g]-h[u]
            ss=[s for s in fl if s!=u and s!=g and sub(u,s) and sub(s,g) and h[s]>h[u]]
            if not ss:
                assert total>=0;wits.append((u,g,[total]+[0]*(len(ats)-1)));continue
            M=np.array([[int(bool(q&s)) for q in ats] for s in ss])
            ds=np.array([h[s]-h[u] for s in ss])
            r=linprog(-ds,A_ub=M.T,b_ub=np.ones(len(ats)),bounds=(0,None),method="highs")
            assert r.success
            z=[Fraction(float(x)).limit_denominator(10000) for x in r.x]
            assert min(z)>=0 and all(sum(x for s,x in zip(ss,z) if s&q)<=1 for q in ats)
            if sum(x*int(t) for x,t in zip(z,ds))>total:
                a=lcm(*(x.denominator for x in z));zz=[int(a*x) for x in z]
                cuts.append(row(list(zip(ss,zz))+[(u,a-sum(zz)),(g,-a)]))
            else:
                y=[Fraction(float(-x)).limit_denominator(10000) for x in r.ineqlin.marginals]
                assert min(y)>=0 and sum(y)<=total
                y[0]+=total-sum(y)
                assert all(sum(x for x,q in zip(y,ats) if s&q)>=h[s]-h[u] for s in ss)
                wits.append((u,g,y))
    return list(set(cuts)),wits

def independent(vv):
    b=dict(zip(F,vv))
    # Use the linear and incomparable-flat relations in (1.1) directly.
    coeff=Counter({f:13*int(bool(f&1))-b.get(f,0) for f in pt+F})
    @lru_cache(None)
    def deg(fs):
        Z=sorted(set(fs),key=int.bit_count)
        if any(not sub(a,b) for a,b in zip(Z,Z[1:])):return 0
        if len(Z)==3:return 1
        f=next(a for a in fs if fs.count(a)>1);i=Z.index(f)
        u=(f^(Z[i-1] if i else 0));u&=-u
        t=((Z[i+1] if i+1<len(Z) else 255)^f);t&=-t
        rem=list(fs);rem.remove(f)
        return -sum((int(bool(s&u))-int(bool(s&t)))*deg(tuple(sorted(rem+[s])))
                    for s in pt+F if s not in Z and (bool(s&u)!=bool(s&t)))
    prod=__import__('math').prod
    V=sum(prod(coeff[s] for s in fs)*(6 if len(set(fs))==3 else 3 if len(set(fs))==2 else 1)*deg(fs)
          for fs in combinations_with_replacement([s for s in coeff if coeff[s]],3))
    # Simplicial K generators e_S=1-[L_{Y_S}^{-1}]. Their square-free
    # or repeated products have Euler value the dragon Hall-Rado indicator.
    a={i:b[i] for i in L}
    a.update({h:b[h]-sum(b[i] for i in L if sub(i,h)) for h in H})
    a[255]=13-sum(a.values())
    def rank(s):return min(4,s.bit_count())-int(s in quad)
    def binom(t,k):return prod(t-j for j in range(k))//__import__('math').factorial(k)
    chi=1
    for k in (1,2,3):
        for fs in combinations_with_replacement([s for s,t in a.items() if t],k):
            if all(rank(__import__('functools').reduce(int.__or__,ss))>j for j in range(1,k+1)
                   for ss in combinations(fs,j)):
                chi+=(-1)**k*prod(binom(a[s],n) for s,n in Counter(fs).items())
    return V,-chi

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
#include <map>
#include <climits>
#include <numeric>
using namespace std;
using A=array<int,69>;using Clock=chrono::steady_clock;
struct Row{int r;vector<pair<int,int>> z;};
vector<Row> R0,R,lazy;
int T,l[28],h[41],ii[28],ig[41],k[28],mark[28];vector<int> in,ext[256],grp[6],ed[41],inc[28],points;
vector<vector<int>> star[41],local,options,stab,stabB;
long long allroot=0,live=0,nodes=0,ln=0,nleaf=0;
Clock::time_point deadline;bool timeout=false,hit=false;
int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}
int cube(int t){return t*t*t;}
bool subset(int s,int t){return (s&t)==s;}
bool readrow(Row&r){
 int n;if(scanf("%d%d",&r.r,&n)!=2)return false;r.z.clear();
 while(n--){int j,w;if(scanf("%d%d",&j,&w)!=2)return false;r.z.push_back({j,w});}return true;
}
bool prop(A&lo,A&hi){
 bool ch;
 do{ch=false;
 for(auto&r:R){int rem=r.r;
  for(auto [j,w]:r.z)rem-=w*(w>0?lo[j]:hi[j]);
  if(rem<0)return false;
  for(auto [j,w]:r.z){
   if(w>0){int t=lo[j]+rem/w;if(t<hi[j]){hi[j]=t;ch=true;}}
   else{int t=hi[j]-rem/(-w);if(t>lo[j]){lo[j]=t;ch=true;}}
  }
 }
 }while(ch);return true;
}
void compress(A lo,A hi){
 map<vector<pair<int,int>>,int> mp;
 for(auto&r:R){
  int c=r.r,mx=0;vector<pair<int,int>> z;
  for(auto [j,w]:r.z)if(lo[j]==hi[j])c-=lo[j]*w;else{z.emplace_back(j,w);mx+=w*(w>0?hi[j]:lo[j]);}
  if(mx<=c)continue;auto it=mp.find(z);if(it==mp.end())mp[z]=c;else it->second=min(c,it->second);
 }
 R.clear();for(auto&item:mp)R.push_back({item.second,item.first});
}
struct Dir{int u,v,w[14],f[14],gc[28][14];
 Dir(int a,int b):u(a),v(b){for(int t=0;t<=13;t++){
  w[t]=3*u*t*t-v*c2(t);f[t]=v*c3(t)-u*cube(t);
  for(int j=0;j<28;j++)gc[j][t]=u*(-39*t*t-2*k[j]*cube(t))+v*((12+k[j]*t)*c2(t)-k[j]*c3(t));
 }}
};vector<Dir> ds;
const int neg=-1000000;
bool bound(const A&lo,const A&hi,const Dir&d){
 int base=1197*d.u-100*d.v,wt[41]={},other[41]={},with[41]={};
 for(int j=0;j<28;j++)if(ii[j]<0){
  int t=lo[j];if(t){
   base+=d.gc[j][t];for(int f:inc[j])wt[f]+=d.w[t];
  }else if(hi[j]){
   int sc=0;for(int f:inc[j])sc+=hi[28+f];
   base+=d.u*max(0,min(k[j],3*sc-39-2*k[j]));
  }
 }
 int top3[256][8]={};
 for(int f=0;f<41;f++){
  if(h[f]==T)continue;
  if(ig[f]<0){
   int a=lo[28+f],b=hi[28+f],best=neg;
   for(int t=a;t<=min(2,b);t++)best=max(best,d.f[t]+wt[f]*t);
   if(b==3){
    int u=h[f]&T,ex=h[f]&~T,w=d.f[3]+3*wt[f];
    // All height-three demands in this restricted interval must contain
    // a common exterior point, since they use the entire residual mass.
    for(int q=0;q<8;q++)top3[u][q]+=max(best,((1<<q)&ex)?w:neg);
   }else base+=best;
  }else for(auto&A:star[f]){
   int z=0;bool internal=false;for(int j:A){if(ii[j]>=0)internal=true;else z+=lo[j];}
   int&dst=internal?with[f]:other[f];dst=max(dst,z);
  }
 }
 for(int U:points)base+=*max_element(top3[U],top3[U]+8);
 int tab[6][11],best[6],at[6];int sum=base;
 for(int a=0;a<(int)in.size();a++){
  int j=in[a];best[a]=neg;
  for(int x=lo[j];x<=hi[j];x++){
   int dp[4]={0,neg,neg,neg};
   for(int f:grp[a]){
    int l0=max({0,lo[28+f]-x,other[f]-x,with[f]}),ub=min(3,hi[28+f]-x);
    int nn[4]={neg,neg,neg,neg};
    for(int g=l0;g<=ub;g++){
     int val=d.u*(-3*x*g*g-cube(g))+d.v*(x*c2(g)+c3(g))+wt[f]*(x+g);
     for(int s=0;s+g<=3;s++)if(dp[s]>neg)nn[s+g]=max(nn[s+g],dp[s]+val);
    }copy(nn,nn+4,dp);
   }
   int mx=*max_element(dp,dp+4);
   tab[a][x]=mx==neg?neg:mx-9*d.u*x*x+2*d.v*c2(x);
   if(tab[a][x]>best[a]){best[a]=tab[a][x];at[a]=x;}
  }
  if(best[a]==neg)return false;sum+=best[a];
 }
 int target=d.u+d.v;if(sum<target)return false;
 for(int pass=0;pass<2;pass++)for(auto&A:local){
  int load=0;for(int a:A)load+=at[a];if(load<=10)continue;
  int saved=0,step=0;
  for(int t=1;t<=512;t*=2){int gain=-10*t;
   for(int a:A){int j=in[a],mx=INT_MIN;
    for(int x=lo[j];x<=hi[j];x++)mx=max(mx,tab[a][x]-t*x);
    gain+=best[a]-mx;
   }
   if(gain<=saved)break;saved=gain;step=t;
  }
  if(step){sum-=saved;if(sum<target)return false;
   for(int a:A){int j=in[a];best[a]=INT_MIN;
    for(int x=lo[j];x<=hi[j];x++){tab[a][x]-=step*x;if(tab[a][x]>best[a]){best[a]=tab[a][x];at[a]=x;}}
   }
  }
 }
 return true;
}
void dfs(A lo,A hi){
 nodes++;if((nodes&511)==1&&Clock::now()>deadline)timeout=true;
 if(timeout||hit||!prop(lo,hi))return;
 for(auto&f:stabB){for(int j:in){
  if(lo[j]>hi[f[j]])return;
  if(lo[j]!=hi[j]||lo[f[j]]!=hi[f[j]]||lo[j]!=lo[f[j]])break;
 }}
 for(auto&d:ds)if(!bound(lo,hi,d))return;
 int j=-1,score=-1,cut=0;
 for(int i=0;i<69;i++)if(lo[i]<hi[i]){
  int s,t;
  if(i<28&&ii[i]>=0){s=200+4*hi[i]+hi[i]-lo[i];t=(lo[i]+hi[i])/2;}
  else if(i>=28){int g=ig[i-28];s=(g>=0?75+5*lo[in[g]]:40)+(hi[i]-lo[i]);t=(lo[i]+hi[i])/2;}
  else{s=50;t=0;}
  if(s>score){j=i;score=s;cut=t;}
 }
 if(j<0){
  nleaf++;printf("LEAF");for(int x:lo)printf(" %d",x);puts("");fflush(stdout);
  int count;if(scanf("%d",&count)!=1)exit(4);if(!count){hit=true;return;}
  while(count--){Row r;if(!readrow(r))exit(4);lazy.push_back(r);R.push_back(r);}return;
 }
 A lowhi=hi;lowhi[j]=cut;dfs(lo,lowhi);lo[j]=cut+1;dfs(lo,hi);
}
void root(){
 stabB.clear();
 for(auto&f:stab){int v=0;
  for(int j=0;j<28;j++)if(mark[j]!=mark[f[j]]){v=mark[j]-mark[f[j]];break;}
  if(v>0)return;if(v==0)stabB.push_back(f);
 }
 allroot++;if(Clock::now()>deadline){timeout=true;return;}
 A lo{},hi{};
 for(int j=0;j<28;j++){
  if(ii[j]>=0)hi[j]=10;
  else if(mark[j])lo[j]=hi[j]=mark[j];else hi[j]=1;
 }
 for(int f=0;f<41;f++){
  if(h[f]==T)lo[28+f]=hi[28+f]=10;
  else hi[28+f]=ig[f]>=0?10:3;
 }
 R=R0;R.insert(R.end(),lazy.begin(),lazy.end());if(!prop(lo,hi))return;live++;compress(lo,hi);dfs(lo,hi);
}
void extgen(int a){
 if(timeout||hit)return;
 if(a==(int)options.size()){root();return;}
 // Most constrained / interesting marked patterns first.
 for(int j:options[a])for(int t=3;t>=2;t--){mark[j]=t;extgen(a+1);mark[j]=0;}
 extgen(a+1);
}
int main(){
 int sec,n,ns;if(scanf("%d%d%d%d",&T,&sec,&n,&ns)!=4)return 2;
 for(int&i:l)if(scanf("%d",&i)!=1)return 2;
 for(int&i:h)if(scanf("%d",&i)!=1)return 2;
 R0.resize(n);for(auto&r:R0)if(!readrow(r))return 2;
 stab.resize(ns,vector<int>(28));for(auto&f:stab)for(int&i:f)if(scanf("%d",&i)!=1)return 2;
 fill(ii,ii+28,-1);fill(ig,ig+41,-1);points.push_back(0);
 for(int q=1;q<=128;q*=2)if(q&T)points.push_back(q);
 for(int j=0;j<28;j++)if(subset(l[j],T)){ii[j]=in.size();in.push_back(j);}else ext[l[j]&T].push_back(j);
 for(int q:points)options.push_back(ext[q]);
 for(int f=0;f<41;f++){
  for(int j=0;j<28;j++)if(subset(l[j],h[f])){
   inc[j].push_back(f);ed[f].push_back(j);if(h[f]!=T&&ii[j]>=0){ig[f]=ii[j];grp[ii[j]].push_back(f);}
  }
  for(int q=1;q<=128;q*=2)if(q&h[f]){
   vector<int> t;for(int j:ed[f])if(l[j]&q)t.push_back(j);star[f].push_back(t);
  }
  for(int j:ed[f])for(int a:ed[f])if(j<a&&!(l[j]&l[a]))star[f].push_back({j,a});
  if(h[f]==T)for(auto a:star[f]){for(int&j:a)j=ii[j];local.push_back(a);}
 }
 for(int j=0;j<28;j++)k[j]=int(inc[j].size())-1;
 for(auto [u,v]:vector<pair<int,int>>{{0,1},{1,12},{1,9},{1,15},{1,0},{1,7},{1,20},{1,30}})ds.emplace_back(u,v);
 deadline=Clock::now()+chrono::seconds(sec);extgen(0);
 printf("END %s canonicalRoots=%lld propagated=%lld nodes=%lld intervalLeaves=%lld learned=%zu\n",
  hit?"HIT":timeout?"budget":"closed",allroot,live,nodes,nleaf,lazy.size());fflush(stdout);
}
'''
def encode(r):
    k,z=r
    return " ".join(map(str,[k,len(z),*(n for term in z for n in term)]))
with TemporaryDirectory() as td:
    path=Path(td);(path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    rr="\n".join(map(encode,sorted(rows)))
    tic=monotonic()
    for sn,sec in [("135",45),("123",51),("124",51),("2468",60),("1256",80)]:
        T=mask(sn);G=[g for g in aut if g[T]==T]
        sec=min(sec,int(268+tic-monotonic()))
        if sec<2:break
        first=f"{T} {sec} {len(rows)} {len(G)}\n"+" ".join(map(str,L+H))+"\n"+rr+"\n"
        first+=" ".join(str(L.index(g[i])) for g in G for i in L)+"\n"
        with subprocess.Popen([str(path/"s")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1) as proc:
            proc.stdin.write(first);proc.stdin.flush()
            for line in proc.stdout:
                if line.startswith("END"):
                    print(sn,line.strip(),"elapsed",round(monotonic()-tic,1),flush=True);break
                assert line.startswith("LEAF")
                vals=list(map(int,line.split()[1:]));cuts,wits=exact_check(vals)
                proc.stdin.write(str(len(cuts))+"\n"+"".join(encode(r)+"\n" for r in cuts));proc.stdin.flush()
                if not cuts:
                    assert len(wits)==477
                    print("FULL INTERVAL HIT",sn,[(name(s),v) for s,v in zip(F,vals) if v],
                          "independent Chow V and simplicial K P",independent(vals),
                          "witnesses ordered by increasing element in G-U",
                          [(name(u),name(g),list(map(str,y))) for u,g,y in wits],flush=True)
            assert proc.wait()==0
```
